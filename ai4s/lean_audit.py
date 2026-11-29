"""Private CI quality audits. This queue never changes a proof's release state."""

import secrets

from psycopg.rows import dict_row
from psycopg.types.json import Jsonb

import artifacts
import goldbach
import lean_review
import review_quality
import web_review
from collaboration import connection, digest


def view(row):
    state = "completed" if row["result"] is not None else ("leased" if row["lease_active"] else "queued")
    return {"audit_id":row["id"], "review_id":str(row["job_id"]), "state":state,
            "requested_at":row["created_at"].isoformat(),
            "finished_at":row["finished_at"].isoformat() if row["finished_at"] else None,
            "result":row["result"]}


def by_review(db, job_id):
    return db.execute("""SELECT *,coalesce(lease_until>now(),false) AS lease_active
        FROM lean_review_audits WHERE job_id=%s""",(job_id,)).fetchone()


def schedule(db, job_id, administrator=None):
    original = by_review(db,job_id)
    if original:
        return view(original)
    row = db.execute("""SELECT j.*,coalesce(a.package,c.package,w.descriptor) AS package,
        coalesce(a.desk,c.desk,w.descriptor->>'desk') AS desk,coalesce(c.kind,w.descriptor->>'kind','prove') AS kind
        FROM lean_review_jobs j LEFT JOIN ai4s_task_work a ON a.id=j.activity_id
        LEFT JOIN goldbach_claims c ON c.id=j.claim_id
        LEFT JOIN goldbach_web_intakes w ON w.submission_id=j.web_submission_id
        WHERE j.id=%s FOR UPDATE OF j""",(job_id,)).fetchone()
    if not row or row["phase"] not in {"pool_passed","fallback_sent","fallback_blocked"}:
        raise ValueError("lean_review_audit_requires_decided_job")
    package = row["package"]
    descriptor = {key:package[key] for key in ("task_id","module","file","imports","statement","statement_sha256")}
    descriptor.update({key:row[key] for key in ("desk","kind","source_sha256","kproof_sha256","environment_sha256")})
    descriptor.update(submission_id=secrets.token_hex(20),review_id=str(job_id),verification_mode="audit")
    db.execute("""INSERT INTO lean_review_audits(id,job_id,requested_by,descriptor)
        VALUES (%s,%s,%s,%s) ON CONFLICT(job_id) DO NOTHING""",
        (descriptor["submission_id"],job_id,administrator,Jsonb(descriptor)))
    return view(by_review(db,job_id))


def request(job_id, administrator):
    with connection() as db:
        return schedule(db.cursor(row_factory=dict_row),job_id,administrator)


def status(job_id):
    with connection() as db:
        row = by_review(db.cursor(row_factory=dict_row),job_id)
    if row is None:
        raise ValueError("lean_review_audit_not_found")
    return view(row)


def input_file(sid, token, part):
    if not lean_review.valid_delivery_lease(sid,token) or part not in {"source","kproof"}:
        raise ValueError("invalid_ci_lease")
    with connection() as db:
        row = db.execute("""SELECT j.owner,j.source_version,j.kproof_version,j.web_submission_id
            FROM lean_review_audits a JOIN lean_review_jobs j ON j.id=a.job_id
            WHERE a.id=%s AND a.lease_digest=%s AND a.result IS NULL AND a.lease_until>now()""",
            (sid,digest(token))).fetchone()
    if not row:
        raise ValueError("invalid_ci_lease")
    owner, source, certificate, web = row
    if web:
        return web_review.read_input(web,part)
    if part=="kproof" and not certificate:
        raise ValueError("invalid_ci_lease")
    return artifacts.read_file(owner,source if part=="source" else certificate,
                               max_size=goldbach.MAX_LEAN_SIZE if part=="source" else artifacts.MAX_SIZE)


def lease():
    token = secrets.token_urlsafe(32)
    with connection() as db:
        row = db.execute("""WITH pending AS (
            SELECT id FROM lean_review_audits WHERE result IS NULL AND (lease_until IS NULL OR lease_until<=now())
            ORDER BY created_at,id FOR UPDATE SKIP LOCKED LIMIT 1)
            UPDATE lean_review_audits a SET lease_digest=%s,lease_until=now()+interval '90 minutes'
            FROM pending p WHERE a.id=p.id RETURNING a.descriptor,a.lease_until""",(digest(token),)).fetchone()
    return {"job":row[0],"lease":token,"expires_at":row[1].isoformat()} if row else {"job":None}


def comparable_outcomes(result):
    if not result or result["guard"]!="passed":
        return {}
    verdicts = {"passed":"passed","rejected":"failed"}
    bound = "failed" if "rejected" in (result["source"],result["kproof"]) else verdicts.get(result["source_certificate_match"])
    return {("source",False):verdicts.get(result["source"]),
            ("certificate",False):verdicts.get(result["kproof"]),("source",True):bound}


def settle(db, sid, job_id, result):
    comparable = comparable_outcomes(result)
    assignments = db.execute("""SELECT id,reviewer,mode,bind_source_certificate,receipt->>'verdict' AS verdict
        FROM lean_review_assignments WHERE job_id=%s AND signature IS NOT NULL AND control_expected IS NULL
        ORDER BY reviewer""",(job_id,)).fetchall()
    for row in assignments:
        expected = comparable.get((row["mode"],row["bind_source_certificate"]))
        if expected:
            review_quality.record_comparison(db,row,expected,row["verdict"],audit_id=sid)
    for (mode, bound), expected in comparable.items():
        if expected is None:
            continue
        db.execute("""INSERT INTO lean_review_credit_settlements(assignment_id,audit_id,points)
            SELECT a.id,%s,CASE WHEN a.receipt->>'verdict'=%s THEN l.points_per_correct_review ELSE 0 END
            FROM lean_review_assignments a JOIN lean_review_contributions l ON l.assignment_id=a.id
            WHERE a.job_id=%s AND a.mode=%s AND a.bind_source_certificate=%s AND l.points_per_correct_review IS NOT NULL
                AND a.signature IS NOT NULL AND a.receipt->>'verdict' IN ('passed','failed') ON CONFLICT DO NOTHING""",
            (sid,expected,job_id,mode,bound))


def report(sid, token, result):
    basic = {"guard","source","kproof","source_certificate_match","frozen_inputs"}
    if not lean_review.valid_delivery_lease(sid,token) or not isinstance(result,dict) or result.keys()!=basic:
        raise ValueError("invalid_ci_audit_result")
    outcomes = ("passed","rejected","resource_limit","not_run")
    guard,source,kproof,match = (result[k] for k in ("guard","source","kproof","source_certificate_match"))
    if (guard not in ("passed","rejected") or source not in outcomes or kproof not in outcomes
            or match not in ("passed","rejected","not_run")
            or (guard=="rejected" and (source,kproof,match)!=("not_run","not_run","not_run"))
            or (match!="not_run" and (source,kproof)!=("passed","passed"))):
        raise ValueError("invalid_ci_audit_result")
    with connection() as conn:
        db = conn.cursor(row_factory=dict_row)
        row = db.execute("""SELECT *,coalesce(lease_until>now(),false) AS lease_active
            FROM lean_review_audits WHERE id=%s AND lease_digest=%s FOR UPDATE""",(sid,digest(token))).fetchone()
        if not row or (row["result"] is None and not row["lease_active"]):
            raise ValueError("invalid_ci_lease")
        descriptor = row["descriptor"]
        hashes = {k:descriptor[k] for k in ("statement_sha256","source_sha256","kproof_sha256","environment_sha256")}
        if result["frozen_inputs"]!=hashes or (not hashes["kproof_sha256"] and kproof!="not_run"):
            raise ValueError("invalid_ci_audit_result")
        if row["result"] is not None and row["result"]!=result:
            raise ValueError("ci_receipt_conflict")
        if row["result"] is None:
            db.execute("UPDATE lean_review_audits SET result=%s,finished_at=now() WHERE id=%s",(Jsonb(result),sid))
            settle(db,sid,row["job_id"],result)
        return view(by_review(db,row["job_id"]))
