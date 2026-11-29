"""Independent AI4S work and fixed file versions."""

import hashlib
import json
import re
import tempfile
import uuid
from pathlib import Path

import httpx

from psycopg.types.json import Jsonb

from collaboration import SHA256, connection, text_value


MAX_SIZE = 100 * 1024 * 1024
CHUNK_SIZE = 1024 * 1024
SPOOL = Path("/var/lib/ai4s-spool")
SOCKET = "/run/ai4s-oss/objects.sock"
WORK = re.compile(r"(?:AW|AI4S-WORK)-([0-9]{6,19})")
FILE = re.compile(r"(?:AF|AI4S-FILE)-([0-9]{6,19})-([0-9]{3,10})")
STEM = re.compile(r"(?:AF|AI4S-FILE)-([0-9]{6,19})")


class StorageUnavailable(Exception):
    pass


def transfer_file():
    return tempfile.SpooledTemporaryFile(max_size=CHUNK_SIZE, dir=SPOOL if SPOOL.is_dir() else None)


def file_chunks(file):
    yield from iter(lambda: file.read(CHUNK_SIZE), b"")


def bounded_number(value, maximum=2**63):
    if not 0 < value < maximum:
        raise ValueError("invalid_ai4s_number")
    return value


def work_number(value):
    m = WORK.fullmatch(value)
    if not m:
        raise ValueError("invalid_ai4s_work_number")
    return bounded_number(int(m[1]))


def work_label(number):
    return f"AW-{number:06}"


def file_label(number, version):
    return f"{file_stem(number)}-{version:03}"


def file_stem(number):
    return f"AF-{number:06}"


def file_name(name):
    text_value({"name": name}, "name", 200)
    if name in (".", "..") or any(c in "/\\" or ord(c) < 32 or ord(c)==127 for c in name):
        raise ValueError("invalid_file_name")
    return name


WORK_FIELDS = "number,title,summary,created_at,project_id,board_task_id"


def work_key(number):
    return f"ai4s/registry/works/{work_label(number)}.json"


def version_key(number, version):
    return f"ai4s/registry/files/{file_stem(number)}/{version:03}.json"


def owned_work(db, owner, number, lock=False):
    query = f"SELECT {WORK_FIELDS} FROM ai4s_works WHERE number=%s AND owner_id=%s"
    row = db.execute(query + (" FOR UPDATE" if lock else ""), (number, owner)).fetchone()
    if not row:
        raise ValueError("work_not_found")
    return row


def describe_work(row):
    return {"work_no": work_label(row[0]), "title": row[1], "summary": row[2],
            "created_at": row[3].isoformat(), "project_id": row[4],
            "board_task_id": str(row[5]) if row[5] else None}


def register_number(db, key, payload):
    db.execute("""INSERT INTO ai4s_number_registry (object_key,payload) VALUES(%s,%s)
        ON CONFLICT (object_key) DO NOTHING""", (key, Jsonb(payload)))


def register_work(db, owner, row):
    work = describe_work(row)
    register_number(db, work_key(row[0]), {"series": "AW", "work_no": work["work_no"],
        "owner_id": str(owner), "project_id": work["project_id"], "board_task_id": work["board_task_id"],
        "created_at": work["created_at"]})


def insert_work(db, owner, title, summary, request, project_id=None, board_task_id=None):
    row = db.execute(f"""INSERT INTO ai4s_works(owner_id,request_id,title,summary,project_id,board_task_id)
        VALUES(%s,%s,%s,%s,%s,%s) ON CONFLICT DO NOTHING RETURNING {WORK_FIELDS}""",
                     (owner,request,title,summary,project_id,board_task_id)).fetchone()
    if not row:
        row = db.execute(f"""SELECT {WORK_FIELDS} FROM ai4s_works WHERE owner_id=%s AND request_id=%s""",
                         (owner,request)).fetchone()
        if not row or row[1:3] != (title,summary) or row[4:] != (project_id,board_task_id):
            raise ValueError("request_id_conflict")
    register_work(db, owner, row)
    return row


def create_work(owner, title, summary, request, project_id=None):
    title, summary = title.strip(), summary.strip()
    text_value({"title":title}, "title", 160)
    if len(summary)>4000 or "\x00" in summary:
        raise ValueError("invalid_summary")
    with connection() as db:
        if project_id and not db.execute("SELECT 1 FROM ai4s_projects WHERE slug=%s",(project_id,)).fetchone():
            raise ValueError("project_not_found")
        if project_id is None:
            previous = db.execute("SELECT project_id FROM ai4s_works WHERE owner_id=%s AND request_id=%s",
                                  (owner,request)).fetchone()
            project_id = previous[0] if previous else "ai4s-platform"
        row = insert_work(db, owner, title, summary, request, project_id)
    publish_number(work_key(row[0]))
    return describe_work(row)

def list_works(owner, before, limit):
    if not 0 <= before < 2**63 or not 1 <= limit <= 100:
        raise ValueError("invalid_page")
    with connection() as db:
        rows = db.execute(f"""SELECT {WORK_FIELDS} FROM ai4s_works
            WHERE owner_id=%s AND (%s=0 OR number<%s) ORDER BY number DESC LIMIT %s""",
                          (owner, before, before, limit+1)).fetchall()
    return {"works":[describe_work(row) for row in rows[:limit]], "has_more":len(rows)>limit,
            "next_before":rows[limit-1][0] if len(rows)>limit else None}


def version_fields(row):
    number, version, name, checksum, size, created = row
    label = file_label(number, version)
    return {"file_no":file_stem(number), "file_version":label, "name":name,
            "sha256":checksum, "size_bytes":size, "created_at":created.isoformat(),
            "download_path":f"/artifacts/files/{label}"}


def work_files(owner, work_no, before, limit):
    if not 0 <= before < 2**63 or not 1 <= limit <= 100:
        raise ValueError("invalid_page")
    number = work_number(work_no)
    with connection() as db:
        record = describe_work(owned_work(db,owner,number))
        rows = db.execute("""SELECT f.number,v.version,f.name,v.sha256,v.size_bytes,v.created_at
            FROM ai4s_files f JOIN ai4s_file_versions v ON v.file_no=f.number AND v.version=f.current_version
            WHERE f.work_no=%s AND (%s=0 OR f.number<%s) ORDER BY f.number DESC LIMIT %s""",
                          (number,before,before,limit+1)).fetchall()
    return {**record, "files":[version_fields(row) for row in rows[:limit]],
            "has_more":len(rows)>limit, "next_before":rows[limit-1][0] if len(rows)>limit else None}


def file_history(owner, file_no, before, limit):
    m = STEM.fullmatch(file_no)
    if not m or not 0 <= before < 2**31 or not 1 <= limit <= 100:
        raise ValueError("invalid_file_or_page")
    number = bounded_number(int(m[1]))
    with connection() as db:
        parent = db.execute("""SELECT f.work_no FROM ai4s_files f JOIN ai4s_works w ON w.number=f.work_no
            WHERE f.number=%s AND w.owner_id=%s""", (number,owner)).fetchone()
        if not parent:
            raise ValueError("file_not_found")
        rows = db.execute("""SELECT f.number,v.version,f.name,v.sha256,v.size_bytes,v.created_at
            FROM ai4s_files f JOIN ai4s_file_versions v ON v.file_no=f.number WHERE f.number=%s
            AND (%s=0 OR v.version<%s) ORDER BY v.version DESC LIMIT %s""",
                          (number,before,before,limit+1)).fetchall()
    return {"work_no":work_label(parent[0]),"versions":[version_fields(row) for row in rows[:limit]],
            "has_more":len(rows)>limit,"next_before":rows[limit-1][1] if len(rows)>limit else None}


def plan_upload(owner, work_no, name, sha256, size_bytes, base_version, request):
    number = work_number(work_no)
    name = file_name(name)
    if not isinstance(sha256,str) or not SHA256.fullmatch(sha256) or not 1 <= size_bytes <= MAX_SIZE:
        raise ValueError("invalid_artifact_size_or_digest")
    if not 0 <= base_version < 2**31-1:
        raise ValueError("invalid_base_version")
    with connection() as db:
        owned_work(db, owner, number, lock=True)
        existing = db.execute("""SELECT id,name,sha256,size_bytes,base_version,expires_at,expires_at>now()
            FROM ai4s_file_uploads WHERE work_no=%s AND request_id=%s""", (number,request)).fetchone()
        if existing:
            if existing[1:5] != (name,sha256,size_bytes,base_version):
                raise ValueError("request_id_conflict")
            upload,expires = existing[0],existing[5]
            finished = version_for_upload(db,upload)
            if not finished and not existing[6]:
                raise ValueError("upload_expired")
        else:
            file = db.execute("SELECT current_version FROM ai4s_files WHERE work_no=%s AND name=%s",
                              (number,name)).fetchone()
            if base_version != (file[0] if file else 0):
                raise ValueError("file_version_conflict")
            upload = uuid.uuid4()
            expires = db.execute("""INSERT INTO ai4s_file_uploads
                (id,work_no,request_id,name,sha256,size_bytes,base_version) VALUES(%s,%s,%s,%s,%s,%s,%s)
                RETURNING expires_at""", (upload,number,request,name,sha256,size_bytes,base_version)).fetchone()[0]
    if existing and finished:
        publish_number(work_key(number))
        publish_number(version_key(finished[0],finished[1]))
        return {"state":"stored", **version_fields(finished)}
    return {"state":"pending","method":"PUT","upload_path":f"/artifacts/uploads/{upload}",
            "expires_at":expires.isoformat(),"size_bytes":size_bytes,"sha256":sha256}


def version_for_upload(db, upload):
    return db.execute("""SELECT f.number,v.version,f.name,v.sha256,v.size_bytes,v.created_at
        FROM ai4s_file_versions v JOIN ai4s_files f ON f.number=v.file_no WHERE v.upload_id=%s""",
                      (upload,)).fetchone()


def gateway(method, key, *, version=None, content=None, sha=None, size=None):
    try:
        with httpx.Client(transport=httpx.HTTPTransport(uds=SOCKET),base_url="http://ai4s-storage",
                          trust_env=False,timeout=90) as client:
            if method=="PUT":
                response=client.put(f"/objects/{key}",content=file_chunks(content),
                                    headers={"x-ai4s-sha256":sha,"Content-Length":str(size)})
                if response.status_code!=200:
                    raise StorageUnavailable("oss_write_failed")
                value=response.json().get("version_id")
                if not isinstance(value,str) or not 1 <= len(value) <= 512:
                    raise StorageUnavailable("oss_version_missing")
                return value
            with client.stream("GET",f"/objects/{key}",params={"version_id":version}) as response:
                if response.status_code!=200:
                    raise StorageUnavailable("oss_read_failed")
                length=0
                for part in response.iter_bytes(chunk_size=CHUNK_SIZE):
                    length+=len(part)
                    if length>size:
                        raise StorageUnavailable("oss_size_limit")
                    content.write(part)
                return length
    except (httpx.HTTPError, OSError, ValueError) as exc:
        raise StorageUnavailable("oss_unavailable") from exc


def publish_number(key):
    with connection() as db:
        row = db.execute("""SELECT payload,object_version FROM ai4s_number_registry
            WHERE object_key=%s FOR UPDATE""", (key,)).fetchone()
        if not row:
            raise StorageUnavailable("number_receipt_missing")
        if not row[1]:
            body = json.dumps(row[0], sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
            with transfer_file() as content:
                content.write(body)
                content.seek(0)
                version = gateway("PUT", key, content=content, sha=hashlib.sha256(body).hexdigest(), size=len(body))
            db.execute("UPDATE ai4s_number_registry SET object_version=%s WHERE object_key=%s", (version,key))


def sync_number_registry():
    with connection() as db:
        pending = db.execute("""SELECT object_key FROM ai4s_number_registry WHERE object_version IS NULL
            ORDER BY recorded_at,object_key LIMIT 100""").fetchall()
    failed = 0
    for key, in pending:
        try:
            publish_number(key)
        except StorageUnavailable:
            failed += 1
    return {"published": len(pending)-failed, "failed": failed}


def register_file(db, work_no, row, key, object_version):
    fields = version_fields(row)
    fields.pop("download_path")
    register_number(db, version_key(row[0],row[1]), {"series":"AF", "work_no":work_label(work_no),
        "object_key":key, "object_version":object_version, **fields})


def finish_upload(owner, upload, content, length, checksum):
    with connection() as db:
        row = db.execute("""SELECT u.work_no,u.name,u.sha256,u.size_bytes,u.base_version,u.expires_at>now()
            FROM ai4s_file_uploads u JOIN ai4s_works w ON w.number=u.work_no
            WHERE u.id=%s AND w.owner_id=%s""", (upload,owner)).fetchone()
        if not row:
            raise ValueError("upload_not_found")
        number,name,expected,size,base,valid=row
        if length!=size or checksum!=expected:
            raise ValueError("file_integrity_mismatch")
        work = owned_work(db,owner,number,lock=True)
        previous=version_for_upload(db,upload)
        if previous:
            recorded = previous
        else:
            if not valid:
                raise ValueError("upload_expired")
            file=db.execute("SELECT number,current_version FROM ai4s_files WHERE work_no=%s AND name=%s",
                            (number,name)).fetchone()
            if (file[1] if file else 0)!=base:
                raise ValueError("file_version_conflict")
            key=f"ai4s/works/{number}/{upload}"
            content.seek(0)
            stored=gateway("PUT",key,content=content,sha=checksum,size=size)
            if file:
                file_no=file[0]
                db.execute("UPDATE ai4s_files SET current_version=%s WHERE number=%s",(base+1,file_no))
            else:
                file_no=db.execute("""INSERT INTO ai4s_files(work_no,name,current_version) VALUES(%s,%s,1)
                    RETURNING number""",(number,name)).fetchone()[0]
            created=db.execute("""INSERT INTO ai4s_file_versions
                (file_no,version,upload_id,object_key,object_version,sha256,size_bytes)
                VALUES(%s,%s,%s,%s,%s,%s,%s) RETURNING created_at""",
                                (file_no,base+1,upload,key,stored,checksum,size)).fetchone()[0]
            recorded = (file_no,base+1,name,checksum,size,created)
            register_file(db, number, recorded, key, stored)
        register_work(db, owner, work)
    publish_number(work_key(number))
    publish_number(version_key(recorded[0],recorded[1]))
    return version_fields(recorded)


def register_existing_numbers():
    with connection() as db:
        for row in db.execute(f"SELECT {WORK_FIELDS},owner_id FROM ai4s_works"):
            register_work(db, row[6], row[:6])
        for row in db.execute("""SELECT f.number,v.version,f.name,v.sha256,v.size_bytes,v.created_at,
                f.work_no,v.object_key,v.object_version
            FROM ai4s_file_versions v JOIN ai4s_files f ON f.number=v.file_no"""):
            register_file(db, row[6], row[:6], row[7], row[8])

def fixed_number(label):
    match=FILE.fullmatch(label)
    if not match:
        raise ValueError("fixed_ai4s_file_version_required")
    return bounded_number(int(match[1])),bounded_number(int(match[2]),2**31)


def submission_key(request_id, source_version, kproof_version, agent):
    return request_id, fixed_number(source_version), fixed_number(kproof_version) if kproof_version else None, agent


def proof_file(db, owner, label, checksum):
    file_no,version=fixed_number(label)
    row=db.execute("""SELECT v.sha256 FROM ai4s_file_versions v JOIN ai4s_files f ON f.number=v.file_no
        JOIN ai4s_works w ON w.number=f.work_no WHERE v.file_no=%s AND v.version=%s AND w.owner_id=%s""",
                   (file_no,version,owner)).fetchone()
    if not row:
        raise ValueError("file_not_found")
    if row[0]!=checksum:
        raise ValueError("proof_file_digest_mismatch")
    return file_no,version


def file_record(db, owner, label):
    file_no,version=fixed_number(label)
    fields = db.execute("""SELECT f.name,v.object_key,v.object_version,v.sha256,v.size_bytes
        FROM ai4s_file_versions v JOIN ai4s_files f ON f.number=v.file_no
        JOIN ai4s_works w ON w.number=f.work_no
        WHERE f.number=%s AND v.version=%s AND w.owner_id=%s""", (file_no,version,owner)).fetchone()
    if not fields:
        raise ValueError("file_not_found")
    return fields


def read_file(owner, label, *, max_size=MAX_SIZE):
    with connection() as db:
        fields = file_record(db, owner, label)
    name,key,stored,checksum,size=fields
    if size > max_size:
        raise ValueError("artifact_exceeds_destination_size_limit")
    content=transfer_file()
    try:
        count=gateway("GET",key,version=stored,content=content,size=size)
        content.seek(0)
        if count!=size or hashlib.file_digest(content,"sha256").hexdigest()!=checksum:
            raise StorageUnavailable("stored_file_integrity_mismatch")
        content.seek(0)
    except BaseException:
        content.close()
        raise
    return name,content,checksum,size
