"""Independently audited calibration examples and reviewer qualification."""

import secrets
import uuid

from psycopg.rows import dict_row
from psycopg.types.json import Jsonb

from collaboration import connection


def configure(administrator, request_id, calibration_percent, pause_after, retire_after):
    if (any(v is not None and (type(v) is not int or not 0<v<2**31) for v in
            (calibration_percent,pause_after,retire_after))
            or (calibration_percent is not None and calibration_percent>100)
            or (pause_after is not None and retire_after is not None and retire_after<pause_after)):
        raise ValueError("invalid_review_quality_policy")
    settings = {"calibration_percent":calibration_percent,"pause_after":pause_after,"retire_after":retire_after}
    with connection() as db:
        db.execute("SELECT 1 FROM lean_review_quality_policy WHERE singleton FOR UPDATE")
        prior = db.execute("SELECT administrator,settings,changed_at FROM lean_review_policy_changes WHERE request_id=%s",
                           (request_id,)).fetchone()
        frozen = {"quality":settings}
        if prior and prior[:2]!=(administrator,frozen):
            raise ValueError("request_id_conflict")
        if prior:
            changed_at = prior[2]
        else:
            db.execute("""UPDATE lean_review_quality_policy SET calibration_percent=%s,pause_after=%s,retire_after=%s
                WHERE singleton""",(calibration_percent,pause_after,retire_after))
            changed_at = db.execute("""INSERT INTO lean_review_policy_changes(request_id,administrator,settings)
                VALUES (%s,%s,%s) RETURNING changed_at""",(request_id,administrator,Jsonb(frozen))).fetchone()[0]
    return {**settings,"request_id":str(request_id),"changed_at":changed_at.isoformat()}


def set_case(job_id, administrator, enabled):
    from lean_audit import comparable_outcomes

    with connection() as db:
        audit = db.execute("SELECT result FROM lean_review_audits WHERE job_id=%s AND result IS NOT NULL",(job_id,)).fetchone()
        if not audit:
            raise ValueError("completed_authoritative_audit_required")
        stages = comparable_outcomes(audit[0])
        expected = {key:stages.get(pair) for key,pair in (("source",("source",False)),
                    ("bound_source",("source",True)),("certificate",("certificate",False)))}
        if not any(expected.values()):
            raise ValueError("comparable_authoritative_audit_required")
        db.execute("""INSERT INTO lean_review_control_cases(job_id,enabled,expected,registered_by)
            VALUES (%s,%s,%s,%s) ON CONFLICT(job_id) DO UPDATE SET enabled=excluded.enabled""",
            (job_id,enabled,Jsonb(expected),administrator))
    return {"review_id":str(job_id),"enabled":enabled,"expected":expected}


def worker_status(db, reviewer):
    return db.execute("SELECT * FROM lean_review_worker_quality WHERE owner=%s",(reviewer,)).fetchone() or {"state":"active"}


def status(reviewer):
    with connection() as conn:
        db = conn.cursor(row_factory=dict_row)
        state = worker_status(db,reviewer)["state"]
        enrolled = db.execute("SELECT enabled FROM lean_review_workers WHERE owner=%s",(reviewer,)).fetchone()
    if not enrolled:
        state = "not_enrolled"
    elif not enrolled["enabled"] and state!="retired":
        state = "disabled"
    return {"user_id":str(reviewer),"qualification_state":state}


def start_requalification(reviewer, administrator):
    with connection() as conn:
        db = conn.cursor(row_factory=dict_row)
        row = db.execute("SELECT state FROM lean_review_worker_quality WHERE owner=%s FOR UPDATE",(reviewer,)).fetchone()
        if not row or row["state"] not in ("paused","requalifying"):
            raise ValueError("paused_review_worker_required")
        if row["state"]=="paused":
            db.execute("""UPDATE lean_review_worker_quality SET state='requalifying',changed_at=now(),
                recovery_id=%s,requested_by=%s WHERE owner=%s""",(uuid.uuid4(),administrator,reviewer))
    return {"user_id":str(reviewer),"qualification_state":"requalifying"}


def can_recover(db, quality, binding, environment):
    return bool(db.execute("""SELECT 1 FROM ci_attestations WHERE binding_id=%s AND manifest_hash=%s
        AND valid_until>now() AND attested_at>=%s""",(binding,environment,quality["changed_at"])).fetchone())


def choose_case(db, reviewer, binding, environment, member, source_match, quality):
    recovery = quality.get("recovery_id") if quality["state"]=="requalifying" else None
    if not recovery:
        policy = db.execute("SELECT calibration_percent FROM lean_review_quality_policy WHERE singleton").fetchone()
        rate = policy["calibration_percent"]
        if not rate or secrets.randbelow(100)>=rate:
            return None
    github = db.execute("""SELECT l.github_uid FROM github_verified_bindings b
        JOIN goldbach_links l ON l.github_uid=b.github_uid WHERE b.binding_id=%s AND l.owner=%s""",
        (binding,reviewer)).fetchone()
    github_uid = github["github_uid"] if github else None
    mode = member["mode"]
    return db.execute("""SELECT j.id,j.web_submission_id,target.expected,
            (%s='source' AND %s AND j.kproof_sha256 IS NOT NULL) AS bind_source_certificate,
            %s::bigint AS github_uid
        FROM lean_review_control_cases c JOIN lean_review_jobs j ON j.id=c.job_id
        CROSS JOIN LATERAL (SELECT c.expected->>(CASE WHEN %s='certificate' THEN 'certificate'
            WHEN %s AND j.kproof_sha256 IS NOT NULL THEN 'bound_source' ELSE 'source' END) AS expected) target
        WHERE c.enabled AND j.environment_sha256=%s AND j.owner IS DISTINCT FROM %s
            AND (j.web_submission_id IS NULL OR (%s::bigint IS NOT NULL AND j.contributor_uid<>%s))
            AND NOT EXISTS (SELECT 1 FROM lean_review_assignments a WHERE a.job_id=j.id
                AND (a.reviewer=%s OR a.reviewer_github_uid=%s))
            AND target.expected IS NOT NULL
            AND NOT EXISTS (SELECT 1 FROM lean_review_quality_events e
                JOIN lean_review_assignments a ON a.id=e.assignment_id JOIN lean_review_jobs previous ON previous.id=a.job_id
                WHERE e.reviewer=%s AND e.correct AND e.expected=target.expected AND a.control_recovery_id=%s
                    AND a.binding_id=%s AND a.verifier_sha256=%s AND a.public_key=%s
                    AND previous.environment_sha256=j.environment_sha256)
        ORDER BY random() LIMIT 1""",
        (mode,source_match,github_uid,mode,source_match,environment,reviewer,github_uid,github_uid,reviewer,github_uid,
         reviewer,recovery,binding,member["verifier_sha256"],member["public_key"])).fetchone()


def record_comparison(db, row, expected, actual, *, audit_id=None):
    if actual not in ("passed","failed"):
        return
    reviewer = row["reviewer"]
    written = db.execute("""INSERT INTO lean_review_quality_events(assignment_id,reviewer,expected,correct,audit_id)
        VALUES (%s,%s,%s,%s,%s) ON CONFLICT DO NOTHING RETURNING assignment_id""",
        (row["id"],reviewer,expected,actual==expected,audit_id)).fetchone()
    if not written:
        return
    db.execute("INSERT INTO lean_review_worker_quality(owner) VALUES (%s) ON CONFLICT DO NOTHING",(reviewer,))
    quality = db.execute("SELECT * FROM lean_review_worker_quality WHERE owner=%s FOR UPDATE",(reviewer,)).fetchone()
    if quality["state"]=="retired":
        return
    if actual==expected:
        if quality["state"]=="requalifying" and row.get("control_recovery_id")==quality["recovery_id"]:
            outcomes = db.execute("""SELECT count(DISTINCT e.expected) AS outcomes
                FROM lean_review_quality_events e JOIN lean_review_assignments a ON a.id=e.assignment_id
                JOIN lean_review_jobs j ON j.id=a.job_id
                WHERE e.reviewer=%s AND e.correct AND a.control_recovery_id=%s AND a.binding_id=%s
                    AND a.verifier_sha256=%s AND a.public_key=%s AND j.environment_sha256=%s""",
                (reviewer,quality["recovery_id"],row["binding_id"],row["verifier_sha256"],row["public_key"],
                 row["environment_sha256"])).fetchone()["outcomes"]
            if outcomes==2:
                db.execute("""UPDATE lean_review_worker_quality SET state='active',changed_at=now(),
                    last_requalified_at=now(),recovery_id=NULL WHERE owner=%s""",(reviewer,))
        return
    policy = db.execute("SELECT pause_after,retire_after FROM lean_review_quality_policy WHERE singleton").fetchone()
    errors = db.execute("""SELECT count(*) AS lifetime,count(*) FILTER (
        WHERE %s::timestamptz IS NULL OR created_at>%s) AS recent
        FROM lean_review_quality_events WHERE reviewer=%s AND NOT correct""",
        (quality["last_requalified_at"],quality["last_requalified_at"],reviewer)).fetchone()
    state = quality["state"]
    if policy["retire_after"] and errors["lifetime"]>=policy["retire_after"]:
        state = "retired"
    elif state=="requalifying" or (policy["pause_after"] and errors["recent"]>=policy["pause_after"]):
        state = "paused"
    if state!=quality["state"]:
        db.execute("""UPDATE lean_review_worker_quality SET state=%s,changed_at=now(),recovery_id=NULL
            WHERE owner=%s""",(state,reviewer))
