"""Accept CI-authenticated Goldbach website submissions into the shared member review pool."""
import hashlib
import uuid
from pathlib import PurePosixPath

from psycopg.rows import dict_row
from psycopg.types.json import Jsonb

import artifacts
import goldbach
import lean_review
from catalogue_sync import DESK_SLUG, TASK_ID
from collaboration import SHA256, connection
from integrations import MODULE


WEB_CERTIFICATE_LIMIT = 512 * 1024**2
SEGMENT_SIZE = artifacts.MAX_SIZE


def validate(job):
    fields = {"submission_id","desk","task_id","kind","module","file","statement","statement_sha256","imports",
              "source_sha256","kproof_sha256","environment_sha256","contributor_uid","contributor_handle"}
    if not isinstance(job,dict) or job.keys()-{"github_pr"}!=fields:
        raise ValueError("invalid_web_review_job")
    for key, pattern in (("submission_id",goldbach.ID),("desk",DESK_SLUG),("task_id",TASK_ID),
                         ("module",MODULE),("statement_sha256",SHA256),("source_sha256",SHA256),("environment_sha256",SHA256)):
        if not isinstance(job[key],str) or not pattern.fullmatch(job[key]):
            raise ValueError("invalid_web_review_job")
    if (job["kind"] not in ("prove","cut","refute") or type(job["contributor_uid"]) is not int
            or not 0<job["contributor_uid"]<2**63 or not isinstance(job["contributor_handle"],str)
            or (len(job["contributor_handle"])>39 or not goldbach.HANDLE.fullmatch(job["contributor_handle"].lower()))
            or job["file"]!="lean/"+job["module"].replace(".","/")+".lean"
            or not isinstance(job["statement"],str) or not job["statement"].strip()
            or hashlib.sha256(job["statement"].encode()).hexdigest()!=job["statement_sha256"]
            or not isinstance(job["imports"],list) or not all(isinstance(i,str) and MODULE.fullmatch(i) for i in job["imports"])
            or (job["kproof_sha256"] is not None and
                (not isinstance(job["kproof_sha256"],str) or not SHA256.fullmatch(job["kproof_sha256"])))):
        raise ValueError("invalid_web_review_job")


    if "github_pr" in job:
        pr=job["github_pr"]
        if (not isinstance(pr,dict) or pr.keys()!={"number","head_sha","comment_id"}
                or type(pr["number"]) is not int or not 0<pr["number"]<=9_999_999
                or type(pr["comment_id"]) is not int or not 0<pr["comment_id"]<2**63
                or not isinstance(pr["head_sha"],str) or not goldbach.ID.fullmatch(pr["head_sha"])
                or job["kproof_sha256"] is not None):
            raise ValueError("invalid_web_review_job")


def web_decision(db, job, review):
    votes = lean_review.review_votes(db,review["id"],include_signatures=True)
    decision = lean_review.decide_reviews(votes,review["require_source_match"])
    if review["phase"] in ("pool_passed","fallback_sent") and decision==("pool_passed","pool_passed"):
        return {"state":"approved","job":{**job,"review_id":str(review["id"]),"review_outcome":"pool_passed",
                                          "unanimous_reviews":votes,"verification_mode":"full",
                                          "review_origin":"website" if review["web_submission_id"] else "mcp_bridge"}}
    if review["phase"] in ("fallback","fallback_blocked") or (decision and decision[0]=="fallback_blocked"):
        return {"state":"held","reason":review["reason"] or (decision[1] if decision else "review_not_released")}
    return {"state":"reviewing","review_id":str(review["id"])}


def register(job):
    validate(job)
    sid=job["submission_id"]
    with connection() as conn:
        db=conn.cursor(row_factory=dict_row)
        db.execute("SELECT pg_advisory_xact_lock(hashtextextended(%s,0))",("web-review:"+sid,))
        bridge=db.execute("""SELECT j.*,c.desk,c.kind,c.package,c.handle,l.github_uid FROM goldbach_submissions s
            JOIN lean_review_jobs j ON j.claim_id=s.claim_id JOIN goldbach_claims c ON c.id=s.claim_id
            LEFT JOIN goldbach_links l ON l.owner=c.owner WHERE s.upstream_id=%s""",(sid,)).fetchone()
        if bridge:
            if "github_pr" in job:
                raise ValueError("web_review_identity_conflict")
            p=bridge["package"]
            if (bridge["desk"]!=job["desk"] or bridge["kind"]!=job["kind"] or bridge["github_uid"]!=job["contributor_uid"]
                    or bridge["handle"].casefold()!=job["contributor_handle"].casefold()
                    or any(bridge[k]!=job[k] for k in ("source_sha256","kproof_sha256","environment_sha256"))
                    or any(p[k]!=job[k] for k in ("task_id","module","file","imports","statement_sha256","statement"))):
                raise ValueError("web_review_identity_conflict")
            return web_decision(db,job,bridge)

        saved=db.execute("SELECT * FROM goldbach_web_intakes WHERE submission_id=%s FOR UPDATE",(sid,)).fetchone()
        if saved and saved["descriptor"]!=job:
            raise ValueError("web_review_identity_conflict")
        db.execute("""UPDATE lean_review_jobs SET phase='fallback_blocked',reason='no_quorum_before_deadline'
            WHERE web_submission_id=%s AND phase='reviewing' AND deadline<=now()""",(sid,))
        review=db.execute("SELECT * FROM lean_review_jobs WHERE web_submission_id=%s",(sid,)).fetchone()
        if review:
            return web_decision(db,job,review)
        baseline=db.execute("SELECT evidence FROM ci_manifests WHERE active AND digest=%s",(job["environment_sha256"],)).fetchone()
        if not baseline or not baseline["evidence"]:
            raise ValueError("web_review_environment_mismatch")
        if not saved:
            lean_review.check_submission_quota(conn,None,github_uid=job["contributor_uid"])
            db.execute("INSERT INTO goldbach_web_intakes(submission_id,descriptor) VALUES (%s,%s)",(sid,Jsonb(job)))
        missing=[part for part,field in (("source","source_object_version"),("kproof","certificate_object_version"))
                 if (part=="source" or job["kproof_sha256"]) and not (saved and saved[field])]
        if missing:
            return {"state":"awaiting_upload","missing":missing}
        lean_review.check_submission_quota(conn,None,github_uid=job["contributor_uid"])
        review=db.execute("""INSERT INTO lean_review_jobs(id,web_submission_id,contributor_uid,contributor_handle,
            request_id,agent,source_sha256,kproof_sha256,environment_sha256,environment,required_pools,
            require_source_match,deadline) VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,3,%s,now()+interval '2 hours') RETURNING *""",
            (uuid.uuid4(),sid,job["contributor_uid"],job["contributor_handle"],uuid.uuid4(),Jsonb({"origin":"goldbach_website"}),
             job["source_sha256"],job["kproof_sha256"],job["environment_sha256"],Jsonb(baseline["evidence"]),bool(job["kproof_sha256"]))).fetchone()
        return web_decision(db,job,review)


def part_fields(part):
    if part=="source":
        return "source_sha256","source_object_version","source_size",goldbach.MAX_LEAN_SIZE
    if part=="kproof":
        return "kproof_sha256","certificate_object_version","certificate_size",WEB_CERTIFICATE_LIMIT
    raise ValueError("invalid_web_review_part")


def store(sid, part, stream, size, sha):
    sha_field,version_field,size_field,limit=part_fields(part)
    if not goldbach.ID.fullmatch(sid) or not 0<size<=limit:
        raise ValueError("invalid_web_review_part")
    with connection() as conn:
        db=conn.cursor(row_factory=dict_row)
        row=db.execute("SELECT * FROM goldbach_web_intakes WHERE submission_id=%s FOR UPDATE",(sid,)).fetchone()
        if not row or row["descriptor"][sha_field]!=sha:
            raise ValueError("web_review_input_mismatch")
        if not row[version_field]:
            key=f"ai4s/web-reviews/{sid}/{part}-{sha}"
            segments = None
            if part=="kproof" and size>SEGMENT_SIZE:
                segments=[]
                remaining=size
                while remaining:
                    quantity=min(remaining,SEGMENT_SIZE)
                    with artifacts.transfer_file() as segment:
                        measured=hashlib.sha256()
                        left=quantity
                        while left:
                            chunk=stream.read(min(left,1024**2))
                            if not chunk:
                                raise ValueError("web_review_input_truncated")
                            segment.write(chunk)
                            measured.update(chunk)
                            left-=len(chunk)
                        segment.seek(0)
                        segment_key=f"{key}/{len(segments)}"
                        version=artifacts.gateway("PUT",segment_key,content=segment,size=quantity,sha=measured.hexdigest())
                    segments.append({"version":version,"size":quantity})
                    remaining-=quantity
                version=segments[0]["version"]
            else:
                version=artifacts.gateway("PUT",key,content=stream,size=size,sha=sha)
            db.execute(f"""UPDATE goldbach_web_intakes SET {version_field}=%s,{size_field}=%s,
                certificate_segments=coalesce(%s,certificate_segments) WHERE submission_id=%s""",
                (version,size,Jsonb(segments) if segments else None,sid))
        elif row[size_field]!=size:
            raise ValueError("web_review_input_mismatch")
    return {"submission_id":sid,"part":part,"sha256":sha}


def read_input(sid,part):
    sha_field,version_field,size_field,_=part_fields(part)
    with connection() as conn:
        row=conn.cursor(row_factory=dict_row).execute("SELECT * FROM goldbach_web_intakes WHERE submission_id=%s",(sid,)).fetchone()
    if not row or not row[version_field]:
        raise ValueError("web_review_input_unavailable")
    job=row["descriptor"]
    sha=job[sha_field]
    content=artifacts.transfer_file()
    try:
        key=f"ai4s/web-reviews/{sid}/{part}-{sha}"
        segments=row["certificate_segments"] if part=="kproof" else None
        if segments:
            count=0
            for index,segment in enumerate(segments):
                received=artifacts.gateway("GET",f"{key}/{index}",version=segment["version"],content=content,size=segment["size"])
                if received!=segment["size"]:
                    raise artifacts.StorageUnavailable("stored_file_integrity_mismatch")
                count+=received
        else:
            count=artifacts.gateway("GET",key,version=row[version_field],content=content,size=row[size_field])
        content.seek(0)
        if count!=row[size_field] or hashlib.file_digest(content,"sha256").hexdigest()!=sha:
            raise artifacts.StorageUnavailable("stored_file_integrity_mismatch")
        content.seek(0)
        return (PurePosixPath(job["file"]).name if part=="source" else "proof.kproof"),content,sha,count
    except BaseException:
        content.close()
        raise
