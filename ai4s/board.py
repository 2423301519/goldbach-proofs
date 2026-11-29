"""The AI4S project board and work relationships."""

import hashlib
import re
import uuid
from urllib.parse import urlsplit

from psycopg.rows import dict_row

import artifacts
import task_work
from collaboration import connection, result_link, text_value

DESK = task_work.BOARD_DESK
GITHUB_REPO = r"[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+"
SHA = re.compile(r"[0-9a-f]{40}")
AW_PR = re.compile(rf"AW-PR-({GITHUB_REPO})#([1-9][0-9]{{0,19}})", re.IGNORECASE)


def projects():
    with connection() as db:
        return [dict(zip(("project_id", "title", "description"), row)) for row in db.execute(
            "SELECT slug,title,description FROM ai4s_projects ORDER BY slug")]


def task_view(row):
    return {**row, "task_id": str(row["task_id"]), "created_at": row["created_at"].isoformat()}


TASK_FIELDS = "id AS task_id,project_id,title,description,state,revision,created_at"


def publish(owner, project_id, title, description, request_id):
    title, description = title.strip(), description.strip()
    text_value({"title": title}, "title", 160)
    text_value({"description": description}, "description", 10000)
    with connection() as db:
        if not db.execute("SELECT 1 FROM ai4s_projects WHERE slug=%s", (project_id,)).fetchone():
            raise ValueError("project_not_found")
        cursor = db.cursor(row_factory=dict_row)
        row = cursor.execute(f"""INSERT INTO ai4s_board_tasks(id,project_id,publisher,request_id,title,description)
            VALUES (%s,%s,%s,%s,%s,%s) ON CONFLICT (publisher,request_id) DO NOTHING
            RETURNING {TASK_FIELDS}""", (uuid.uuid4(),project_id,owner,request_id,title,description)).fetchone()
        if row is None:
            row = cursor.execute(f"""SELECT {TASK_FIELDS} FROM ai4s_board_tasks
                WHERE publisher=%s AND request_id=%s""", (owner,request_id)).fetchone()
            if (row["project_id"],row["title"],row["description"]) != (project_id,title,description):
                raise ValueError("request_id_conflict")
    return task_view(row)


def tasks(project_id, state, offset, limit):
    if state not in ("open", "closed", "all") or not 0 <= offset <= 1000000 or not 1 <= limit <= 100:
        raise ValueError("invalid_page_or_state")
    with connection() as db:
        rows = db.cursor(row_factory=dict_row).execute(f"""SELECT {TASK_FIELDS} FROM ai4s_board_tasks
            WHERE (%s='' OR project_id=%s) AND (%s='all' OR state=%s)
            ORDER BY created_at DESC,id DESC LIMIT %s OFFSET %s""",
            (project_id,project_id,state,state,limit+1,offset)).fetchall()
    counts = task_work.count_working(DESK, [str(row["task_id"]) for row in rows[:limit]])
    return {"tasks": [{**task_view(row), "working_count": counts.get(str(row["task_id"]),0)}
                      for row in rows[:limit]], "next_offset": offset+limit if len(rows)>limit else None}


def get_task(db, task_id, *, lock=False):
    row = db.cursor(row_factory=dict_row).execute(f"SELECT {TASK_FIELDS} FROM ai4s_board_tasks WHERE id=%s"
        + (" FOR SHARE" if lock else ""), (task_id,)).fetchone()
    if row is None:
        raise ValueError("board_task_not_found")
    return row


def task(task_id, include_workers=False):
    with connection() as db:
        row = get_task(db, task_id)
    result = {**task_view(row), "working_count": task_work.count_working(DESK, [str(task_id)]).get(str(task_id),0)}
    if include_workers:
        result["workers"] = task_work.list_working(DESK, str(task_id))
    return result


def close(task_id, expected_revision):
    with connection() as db:
        row = db.cursor(row_factory=dict_row).execute(f"""UPDATE ai4s_board_tasks
            SET state='closed',revision=revision+1 WHERE id=%s AND revision=%s AND state='open'
            RETURNING {TASK_FIELDS}""", (task_id,expected_revision)).fetchone()
        if row is None:
            row = get_task(db, task_id)
            if (row["state"],row["revision"]) != ("closed",expected_revision+1):
                raise ValueError("board_task_revision_conflict")
        db.execute("""UPDATE ai4s_task_work SET ended_at=now(),updated_at=now()
            WHERE desk=%s AND task_id=%s AND ended_at IS NULL""", (DESK,str(task_id)))
    return task_view(row)


def progress(owner, work_no, state, summary, request_id):
    if state not in ("in_progress","blocked","completed"):
        raise ValueError("invalid_work_state")
    summary = text_value({"summary": summary.strip()}, "summary", 4000)
    number = artifacts.work_number(work_no)
    with connection() as db:
        work = artifacts.owned_work(db,owner,number,lock=True)
        row = db.execute("""INSERT INTO ai4s_work_updates(work_no,request_id,state,summary)
            VALUES (%s,%s,%s,%s) ON CONFLICT (work_no,request_id) DO NOTHING RETURNING seq,state,summary,created_at""",
            (number,request_id,state,summary)).fetchone()
        if row is None:
            row = db.execute("""SELECT seq,state,summary,created_at FROM ai4s_work_updates
                WHERE work_no=%s AND request_id=%s""", (number,request_id)).fetchone()
            if row[1:3] != (state,summary):
                raise ValueError("request_id_conflict")
        if work[5] and state == "completed":
            db.execute("""UPDATE ai4s_task_work SET ended_at=now(),updated_at=now()
                WHERE work_no=%s AND ended_at IS NULL""", (number,))
    return {"work_no": artifacts.work_label(number), **update_view(row)}


def update_view(row):
    return {"update_id": row[0], "state": row[1], "summary": row[2], "created_at": row[3].isoformat()}


def github_ref(kind, url, revision):
    path = urlsplit(url).path
    pattern = {"pull_request": r"pull/[1-9][0-9]*", "commit": r"commit/[0-9a-f]{40}",
               "ci_run": r"actions/runs/[1-9][0-9]*(?:/attempts/[1-9][0-9]*)?"}[kind]
    if urlsplit(url).netloc != "github.com" or not re.fullmatch(rf"/{GITHUB_REPO}/{pattern}",path):
        raise ValueError("invalid_github_reference")
    owner, repo, suffix = path.lower().split("/",3)[1:]
    if kind == "pull_request" and not SHA.fullmatch(revision):
        raise ValueError("pr_head_sha_required")
    if kind == "commit" and revision not in ("",suffix.split("/")[-1]):
        raise ValueError("commit_sha_conflict")
    return f"https://github.com/{owner}/{repo}/{suffix}"


def pr_label(repo, number):
    return f"AW-PR-{repo.lower()}#{number}"


def pr_location(label):
    match = AW_PR.fullmatch(label)
    if not match:
        raise ValueError("invalid_aw_pr_number")
    return match[1].lower(), int(match[2])


def reference_view(kind, url, revision):
    result = {"kind": kind, "url": url, "revision": revision or None, "source": "member_declared"}
    if kind == "pull_request":
        repo, number = urlsplit(url).path.removeprefix("/").split("/pull/")
        result["aw_pr_no"] = pr_label(repo, number)
    return result


def link_reference(owner, work_no, kind, url, revision):
    url = result_link(url)
    revision = revision.strip().lower()
    if len(revision)>120 or any(ord(char)<32 for char in revision):
        raise ValueError("invalid_revision")
    if kind in ("pull_request","commit","ci_run"):
        url = github_ref(kind,url,revision)
        if kind == "commit":
            revision = url.split("/")[-1]
    elif kind not in ("deployment","change"):
        raise ValueError("invalid_reference_kind")
    number = artifacts.work_number(work_no)
    record = reference_view(kind,url,revision)
    aw = artifacts.work_label(number)
    key = None
    with connection() as db:
        work = artifacts.owned_work(db,owner,number)
        db.execute("""INSERT INTO ai4s_work_references(work_no,kind,url,revision) VALUES(%s,%s,%s,%s)
            ON CONFLICT DO NOTHING""", (number,kind,url,revision))
        if kind == "pull_request":
            digest = hashlib.sha256(url.encode()).hexdigest()
            key = f"ai4s/registry/pr/{aw}/{digest}/{revision}.json"
            artifacts.register_number(db,key,{"series":"AW-PR","work_no":aw,"project_id":work[4],**record})
    if key:
        artifacts.publish_number(key)
    return {"work_no":aw,**record}


def find_work(owner, url, project_id, before, limit):
    if url.upper().startswith("AW-PR-"):
        repo, number = pr_location(url)
        url = f"https://github.com/{repo}/pull/{number}"
    elif url:
        url = result_link(url)
    if url and urlsplit(url).netloc == "github.com":
        url = url.rstrip("/").lower()
    if not 0 <= before < 2**63 or not 1 <= limit <= 100:
        raise ValueError("invalid_page")
    with connection() as db:
        rows = db.execute(f"""SELECT {artifacts.WORK_FIELDS} FROM ai4s_works w
            WHERE owner_id=%s AND (%s='' OR project_id=%s) AND (%s=0 OR number<%s)
            AND (%s='' OR EXISTS (SELECT 1 FROM ai4s_work_references r WHERE r.work_no=w.number AND r.url=%s))
            ORDER BY number DESC LIMIT %s""", (owner,project_id,project_id,before,before,url,url,limit+1)).fetchall()
    return {"works": [artifacts.describe_work(row) for row in rows[:limit]],
            "next_before": rows[limit-1][0] if len(rows)>limit else None}


def read_work(owner, work_no):
    number = artifacts.work_number(work_no)
    with connection() as db:
        row = artifacts.owned_work(db,owner,number)
        activity = db.cursor(row_factory=dict_row).execute(
            task_work.ACTIVITY + "WHERE a.work_no=%s AND a.owner=%s ORDER BY (a.ended_at IS NULL) DESC,a.started_at DESC LIMIT 1", (number,owner)).fetchone()
        current = task_work.view(activity) if activity else None
        changes = db.execute("""SELECT seq,state,summary,created_at FROM ai4s_work_updates WHERE work_no=%s
            ORDER BY seq DESC LIMIT 25""", (number,)).fetchall()
        references = db.execute("""SELECT kind,url,revision FROM ai4s_work_references WHERE work_no=%s
            ORDER BY kind,url,revision LIMIT 100""", (number,)).fetchall()
        submissions = db.execute("""SELECT j.id::text,j.request_id::text,j.source_version,j.kproof_version,
              j.phase,c.id::text,coalesce(s.upstream_id,j.direct_submission_id),s.status->>'state',coalesce(cr.receipt->'run_id',s.status->'run_id'),
              coalesce(cr.receipt->'run_attempt',s.status->'run_attempt'),s.status->'check_id',s.status->>'published_sha'
            FROM ai4s_task_work a LEFT JOIN goldbach_claims c ON c.owner=a.owner AND c.request_id=a.id
            LEFT JOIN lean_review_jobs j ON j.claim_id=c.id OR j.activity_id=a.id
            LEFT JOIN goldbach_submissions s ON s.claim_id=c.id
            LEFT JOIN LATERAL (SELECT receipt FROM goldbach_ci_receipts WHERE direct_id=j.direct_submission_id
                ORDER BY run_id DESC,run_attempt DESC LIMIT 1) cr ON true
            WHERE a.work_no=%s AND (j.id IS NOT NULL OR s.claim_id IS NOT NULL)""", (number,)).fetchall()
        external = db.execute("""SELECT s.id::text,s.external_run_url,p.desk,p.task_id,c.run_id,c.verdict
            FROM proof_submissions s JOIN publications p ON p.id=s.publication_id
            LEFT JOIN ci_results c ON c.submission_id=s.id WHERE s.work_no=%s
            ORDER BY s.created_at DESC,c.recorded_at DESC LIMIT 101""", (number,)).fetchall()
    return {**artifacts.describe_work(row), "owner_id": str(owner),
            "task": {key: current[key] for key in ("activity_id","desk","task_id","statement_sha256",
                       "state","reminder_id","last_report_at","official_claim_id")} if current else None,
            "updates": [update_view(change) for change in changes],
            "references": [reference_view(*item) for item in references],
            "fast_track_submissions": [dict(zip(("review_id","request_id","source_file_version",
                "kproof_file_version","review_phase","official_claim_id","submission_id","desk_state",
                "run_id","run_attempt","check_id","published_sha"), receipt)) for receipt in submissions],
            "linked_submissions": [dict(zip(("submission_id","url","desk","task_id","run_id","verdict"), item))
                                   for item in external[:100]], "linked_submissions_truncated": len(external)>100}
