"""Private, independently signed Lean reviews for AI4S submissions."""

import json
import os
import secrets
import re
import uuid
from pathlib import PurePosixPath

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from psycopg.errors import UniqueViolation
from psycopg.rows import dict_row
from psycopg.types.json import Jsonb

import artifacts
import goldbach
import review_quality
from catalogue_sync import check_task_admission, local_task_package
from collaboration import SHA256, connection, digest

REVIEW_STATE = {"reviewing":"reviewing", "pool_passed":"main_ci_queued", "fallback":"review_not_released",
                "fallback_sent":"main_ci_submitted", "fallback_blocked":"review_not_released"}


def direct_intake_enabled():
    return os.environ.get("AI4S_CI_INTAKE") == "direct"


def validate_peak_memory(peak_memory_bytes):
    if peak_memory_bytes is not None and (type(peak_memory_bytes) is not int or not 0 < peak_memory_bytes < 2**63):
        raise ValueError("invalid_peak_memory_bytes")


def compilation_report(peak_memory_bytes):
    if peak_memory_bytes is None:
        return {}
    gib = 1024**3
    level, reward_percent = None, None
    if peak_memory_bytes < 12 * gib:
        level, reward_percent = "L1", 5
    elif peak_memory_bytes > 12 * gib:
        level, reward_percent = "L2", 10
    return {"compilation_report": {"peak_memory_bytes":peak_memory_bytes,"source":"agent_reported",
                                   "level":level,"estimated_reward_percent":reward_percent}}


def review_state(phase, direct):
    if direct and phase=="pool_passed":
        return "awaiting_ci_pickup"
    return REVIEW_STATE[phase]


def canonical_receipt(receipt):
    return json.dumps(receipt, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def configure_worker(owner, pool, mode, public_key, verifier_sha256, enabled):
    if (not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,59}", pool) or mode not in {"source", "certificate"}
            or not SHA256.fullmatch(public_key) or not SHA256.fullmatch(verifier_sha256)):
        raise ValueError("invalid_review_worker_configuration")
    try:
        with connection() as db:
            db.execute("""INSERT INTO lean_review_workers VALUES (%s,%s,%s,%s,%s,%s)
                ON CONFLICT(owner) DO UPDATE SET pool=excluded.pool,mode=excluded.mode,
                    public_key=excluded.public_key,verifier_sha256=excluded.verifier_sha256,enabled=excluded.enabled""",
                       (owner, pool, mode, bytes.fromhex(public_key), verifier_sha256, enabled))
    except UniqueViolation as exc:
        raise ValueError("review_key_already_enrolled") from exc
    return {"user_id":str(owner), "pool":pool, "mode":mode, "enabled":enabled}


def configure_policy(administrator, request_id, hourly_limit, inflight_limit, points_per_correct, audit_sample_percent=None):
    settings = {"max_submissions_per_account_hour":hourly_limit, "max_inflight_per_account":inflight_limit,
                "points_per_correct_review":points_per_correct}
    if any(v is not None and (type(v) is not int or not 0 < v < 2**31) for v in settings.values()):
        raise ValueError("invalid_lean_review_policy")
    if audit_sample_percent is not None and (type(audit_sample_percent) is not int or not 1<=audit_sample_percent<=100):
        raise ValueError("invalid_lean_review_policy")
    settings["audit_sample_percent"] = audit_sample_percent
    with connection() as db:
        db.execute("SELECT 1 FROM lean_review_policy WHERE singleton FOR UPDATE")
        prior = db.execute("SELECT administrator,settings,changed_at FROM lean_review_policy_changes WHERE request_id=%s",
                           (request_id,)).fetchone()
        if prior:
            if prior[0]!=administrator or {"audit_sample_percent":None,**prior[1]}!=settings:
                raise ValueError("request_id_conflict")
            changed = prior[2]
        else:
            db.execute("""UPDATE lean_review_policy SET max_per_owner_hour=%s,max_inflight_per_owner=%s,
                          points_per_correct_review=%s,audit_sample_percent=%s WHERE singleton""",
                       (hourly_limit,inflight_limit,points_per_correct,audit_sample_percent))
            changed = db.execute("""INSERT INTO lean_review_policy_changes(request_id,administrator,settings)
                VALUES (%s,%s,%s) RETURNING changed_at""",(request_id,administrator,Jsonb(settings))).fetchone()[0]
    return {**settings,"required_pools":3,"request_id":str(request_id),"changed_at":changed.isoformat()}


def operations_status():
    with connection() as db:
        workers,pools,source_pools = db.execute("""SELECT count(*),count(DISTINCT w.pool),
            count(DISTINCT w.pool) FILTER (WHERE w.mode='source') FROM lean_review_workers w
            LEFT JOIN lean_review_worker_quality q ON q.owner=w.owner
            WHERE w.enabled AND coalesce(q.state,'active')='active'""").fetchone()
        credited,points = db.execute("""SELECT count(*) FILTER (WHERE points>0),coalesce(sum(points),0)
            FROM lean_review_credit_settlements""").fetchone()
        pending,completed = db.execute("""SELECT count(*) FILTER (WHERE result IS NULL),
            count(*) FILTER (WHERE result IS NOT NULL) FROM lean_review_audits""").fetchone()
        quality = dict(db.execute("""SELECT coalesce(q.state,'active'),count(*) FROM lean_review_workers w
            LEFT JOIN lean_review_worker_quality q ON q.owner=w.owner WHERE w.enabled GROUP BY 1"""))
    return {"enabled_workers":workers,"enabled_pools":pools,"source_capable_pools":source_pools,
            "pool_count_sufficient_for_certificate_jobs":pools>=3 and source_pools>=1,
            "pool_count_sufficient_for_source_only_jobs":source_pools>=3,
            "credited_review_receipts":credited,"total_reviewer_points":points,
            "audits_pending":pending,"audits_completed":completed,"qualification_states":quality}


def result(db, job):
    receipts = db.execute("""SELECT DISTINCT ON (pool) pool,mode,receipt->>'verdict' AS verdict,
        receipt->>'evidence_sha256' AS evidence_sha256
        FROM lean_review_assignments WHERE job_id=%s AND receipt IS NOT NULL AND control_expected IS NULL
        ORDER BY pool, CASE receipt->>'verdict' WHEN 'failed' THEN 0 WHEN 'passed' THEN 1 ELSE 2 END""",
                          (job["id"],)).fetchall()
    phase = job["phase"]
    accepted = job["acceptance"]
    passed = accepted or [r for r in receipts if r["verdict"]=="passed"]
    pool_verdict = "passed" if accepted else "failed" if job["reason"]=="pool_rejected" else None
    direct = job["activity_id"] is not None
    route = {"submission_id":job["direct_submission_id"],"handoff":"ci_pull"} if direct else {}
    verdict = None
    state = review_state(phase,direct)
    if direct and job["ci_received_at"]:
        state = "ci_received"
        official = db.execute("""SELECT receipt,publication,settlement FROM goldbach_ci_receipts WHERE direct_id=%s
            ORDER BY run_id DESC,run_attempt DESC LIMIT 1""",(job["direct_submission_id"],)).fetchone()
        if official:
            receipt = official["receipt"]
            state = {"ACCEPTED":"ci_accepted","REJECTED":"ci_rejected","ERROR":"ci_error"}[receipt["verdict"]]
            verdict = {"ACCEPTED":"passed","REJECTED":"failed"}.get(receipt["verdict"])
            route["ci_receipt"] = receipt
            if official["publication"] is not None:
                route["publication"] = official["publication"]
            if official["settlement"] is not None:
                route["settlement"] = official["settlement"]
    return {**route, **compilation_report(job["peak_memory_bytes"]),
            "review_id":str(job["id"]), "claim_id":str(job["claim_id"] or job["activity_id"]),
            "state":state,
            "proof_sha256":job["source_sha256"], "kproof_sha256":job["kproof_sha256"],
            "verdict":verdict, "verification_source":"goldbach_ci" if direct else "goldbach_main_ci", "pool_verdict":pool_verdict,
            "required_independent_pools":job["required_pools"], "passed_pools":len(passed),
            "source_certificate_match_required":job["require_source_match"],
            "source_certificate_matched":bool(accepted and any(r.get("bind_source_certificate") for r in accepted)),
            "source_replay_verified":bool(accepted and any(r["mode"]=="source" for r in accepted)),
            "ai4s_queued_at":job["created_at"].isoformat(),"deadline":job["deadline"].isoformat(), "main_ci_handoff_reason":job["reason"],
            "main_ci_error":job["fallback_error"], "pool_results":receipts}


def submission_inputs(db, owner, package, source_version, kproof_version):
    # Bind the review to the active CI baseline, regardless of where the author wrote the proof.
    baseline = db.execute("SELECT digest,evidence FROM ci_manifests WHERE active").fetchone()
    if not baseline or not baseline[1]:
        raise ValueError("awaiting_ci_manifest")
    name, _, _, proof_hash, size = artifacts.file_record(db, owner, source_version)
    if name != PurePosixPath(package["file"]).name:
        raise ValueError("goldbach_assigned_proof_filename_required")
    if size > goldbach.MAX_LEAN_SIZE:
        raise ValueError("artifact_exceeds_destination_size_limit")
    if not kproof_version:
        return baseline, proof_hash, None
    kproof_name, _, _, kernel_hash, kproof_size = artifacts.file_record(db, owner, kproof_version)
    if not kproof_name.endswith(".kproof"):
        raise ValueError("goldbach_kproof_file_required")
    if kproof_size < len(goldbach.KPROOF_MAGIC):
        raise ValueError("goldbach_invalid_kproof_format")
    return baseline, proof_hash, kernel_hash


def check_submission_quota(db, owner, *, serialize=True, github_uid=None):
    policy = db.execute("""SELECT max_per_owner_hour,max_inflight_per_owner FROM lean_review_policy
                           WHERE singleton FOR SHARE""").fetchone()
    hourly_limit, inflight_limit = policy
    if hourly_limit is None and inflight_limit is None:
        return
    if github_uid is None and owner is not None:
        link = db.execute("SELECT github_uid FROM goldbach_links WHERE owner=%s",(owner,)).fetchone()
        github_uid = link[0] if link else None
    if serialize:
        db.execute("SELECT pg_advisory_xact_lock(hashtextextended(%s,0))", ("contributor-quota:" + str(github_uid or owner),))
    recent, inflight = db.execute("""SELECT count(*) FILTER (WHERE j.created_at>now()-interval '1 hour'),
        count(*) FILTER (WHERE j.phase<>'fallback_blocked' AND
           (j.phase<>'reviewing' OR j.deadline>now()) AND
           NOT EXISTS (SELECT 1 FROM goldbach_ci_receipts cr WHERE cr.direct_id=j.direct_submission_id OR cr.web_id=j.web_submission_id) AND
           coalesce(s.status->>'state','') NOT IN ('accepted','rejected','released','expired','error'))
        FROM lean_review_jobs j LEFT JOIN goldbach_submissions s ON s.claim_id=j.claim_id
        LEFT JOIN goldbach_links l ON l.owner=j.owner
        WHERE j.owner=%s OR coalesce(j.contributor_uid,l.github_uid)=%s""",(owner,github_uid)).fetchone()
    if hourly_limit is not None and recent >= hourly_limit:
        raise ValueError("goldbach_hourly_submission_limit")
    if inflight_limit is not None and inflight >= inflight_limit:
        raise ValueError("goldbach_inflight_submission_limit")


def verified_contributor(db, owner, binding):
    row = db.execute("""SELECT l.github_uid,l.handle FROM github_verified_bindings b
        JOIN goldbach_links l ON l.github_uid=b.github_uid WHERE b.binding_id=%s AND l.owner=%s""",
        (binding,owner)).fetchone()
    if not row:
        raise ValueError("github_verified_binding_required")
    return row


def existing_submission(cursor, job, request_id, source, certificate, agent, peak_memory_bytes):
    recorded = artifacts.submission_key(job["request_id"],job["source_version"],job["kproof_version"],job["agent"])
    if recorded != artifacts.submission_key(request_id,source,certificate,agent) or job["peak_memory_bytes"] != peak_memory_bytes:
        raise ValueError("goldbach_submission_payload_frozen")
    return result(cursor,job)


def queue_activity(db, row, binding, source, certificate, request_id, agent, peak_memory_bytes=None):
    owner = row["owner"]
    cursor = db.cursor(row_factory=dict_row)
    prior = cursor.execute("SELECT * FROM lean_review_jobs WHERE activity_id=%s",(row["id"],)).fetchone()
    if prior:
        return existing_submission(cursor,prior,request_id,source,certificate,agent,peak_memory_bytes)
    uid, handle = verified_contributor(db,owner,binding)
    if any(not goldbach.AGENT_LABEL.fullmatch(v) for v in agent.values()):
        raise ValueError("invalid_goldbach_agent_metadata")
    current = local_task_package(db,row["desk"],row["task_id"],row["statement_sha256"],for_submission=True)
    if any(current[k] != row["package"].get(k) for k in ("module","file","imports","statement_sha256")):
        raise ValueError("goldbach_frozen_task_changed_refresh_before_resubmitting")
    environment, proof_hash, cert_hash = submission_inputs(db,owner,current,source,certificate)
    for label in (source,certificate):
        number,_ = artifacts.fixed_number(label)
        if not db.execute("SELECT 1 FROM ai4s_files WHERE work_no=%s AND number=%s",(row["work_no"],number)).fetchone():
            raise ValueError("proof_artifacts_must_belong_to_work")
    db.execute("SELECT pg_advisory_xact_lock(hashtextextended(%s,0))",("review-quota:"+str(owner),))
    check_submission_quota(db,owner,github_uid=uid)
    if db.execute("SELECT 1 FROM lean_review_jobs WHERE owner=%s AND activity_id IS NOT NULL AND request_id=%s",
                  (owner,request_id)).fetchone():
        raise ValueError("request_id_conflict")
    db.execute("SELECT pg_advisory_xact_lock(hashtextextended(%s,0))",
               (f"grace-roster:{row['desk']}:{row['task_id']}",))
    cutoff = current.get("grace", {}).get("closes_at")
    if os.environ.get("AI4S_GRACE_ENFORCED") == "1":
        cutoff = check_task_admission(row["desk"], row["task_id"], row["statement_sha256"], for_submission=True)
    job = cursor.execute("""WITH submitted AS MATERIALIZED (SELECT clock_timestamp() AS at)
        INSERT INTO lean_review_jobs
        (id,activity_id,direct_submission_id,contributor_uid,contributor_handle,owner,binding_id,request_id,agent,
         source_version,source_sha256,kproof_version,kproof_sha256,environment_sha256,environment,
         require_source_match,required_pools,deadline,created_at,peak_memory_bytes)
        SELECT %s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,true,required_pools,
            submitted.at+interval '2 hours',submitted.at,%s
        FROM lean_review_policy CROSS JOIN submitted WHERE singleton
            AND (%s::bigint IS NULL OR submitted.at<to_timestamp(%s)) RETURNING *""",
        (uuid.uuid4(),row["id"],secrets.token_hex(20),uid,handle,owner,binding,request_id,Jsonb(agent),
         source,proof_hash,certificate,cert_hash,environment[0],Jsonb(environment[1]),peak_memory_bytes,cutoff,cutoff)).fetchone()
    if job is None:
        raise ValueError("grace_submission_closed")
    return result(cursor,job)


def queue(owner, binding, claim_id, source_version, kproof_version, request_id, agent, peak_memory_bytes=None):
    if any(not goldbach.AGENT_LABEL.fullmatch(label) for label in agent.values()):
        raise ValueError("invalid_goldbach_agent_metadata")
    with connection() as db:
        _, _, _, _, package, released = goldbach.owned_claim(db, owner, claim_id, lock=True)
        if released:
            raise ValueError("goldbach_claim_released")
        cursor = db.cursor(row_factory=dict_row)
        existing = cursor.execute("SELECT * FROM lean_review_jobs WHERE claim_id=%s", (claim_id,)).fetchone()
        if existing:
            return existing_submission(cursor,existing,request_id,source_version,kproof_version,agent,peak_memory_bytes)
        if db.execute("SELECT 1 FROM goldbach_submissions WHERE claim_id=%s", (claim_id,)).fetchone():
            legacy = True
        else:
            legacy = False
            baseline, proof_hash, kernel_hash = submission_inputs(
                db, owner, package, source_version, kproof_version)
            check_submission_quota(db, owner)
            expiry = package.get("expires_at")
            if type(expiry) is not int or expiry <= 0:
                raise ValueError("goldbach_claim_expiry_unavailable")
            inserted = cursor.execute("""INSERT INTO lean_review_jobs
                (id,claim_id,owner,binding_id,request_id,agent,source_version,source_sha256,kproof_version,
                 kproof_sha256,environment_sha256,environment,require_source_match,required_pools,deadline,peak_memory_bytes)
                SELECT %s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,
                    %s,(SELECT required_pools FROM lean_review_policy WHERE singleton),
                    least(now()+interval '2 hours',to_timestamp(%s)-interval '10 minutes'),%s
                WHERE to_timestamp(%s)>now() RETURNING *""",
                (uuid.uuid4(),claim_id,owner,binding,request_id,Jsonb(agent),source_version,proof_hash,kproof_version,
                 kernel_hash,baseline[0],Jsonb(baseline[1]),bool(kernel_hash),expiry,peak_memory_bytes,expiry)).fetchone()
            if not inserted:
                raise ValueError("goldbach_lease_expired")
            return result(cursor, inserted)
    if legacy:
        return goldbach.submit(owner,binding,claim_id,source_version,kproof_version,request_id,agent)


def worker(db, reviewer):
    row = db.execute("SELECT * FROM lean_review_workers WHERE owner=%s AND enabled", (reviewer,)).fetchone()
    if not row:
        raise ValueError("review_worker_not_enrolled")
    return row


def review_row(db, assignment, reviewer, binding, lock=False):
    row = db.execute("""SELECT a.*,j.phase,j.deadline,j.owner,j.source_version,j.source_sha256,j.kproof_version,j.peak_memory_bytes,
        j.kproof_sha256,j.environment_sha256,j.environment,j.required_pools,j.require_source_match,j.activity_id,j.web_submission_id,j.contributor_uid,web.certificate_size AS web_certificate_size,coalesce(c.package,w.package,web.descriptor) AS package,coalesce(c.kind,web.descriptor->>'kind','prove') AS kind
        FROM lean_review_assignments a JOIN lean_review_jobs j ON j.id=a.job_id
        LEFT JOIN goldbach_claims c ON c.id=j.claim_id LEFT JOIN ai4s_task_work w ON w.id=j.activity_id LEFT JOIN goldbach_web_intakes web ON web.submission_id=j.web_submission_id WHERE a.id=%s AND a.reviewer=%s AND a.binding_id=%s"""
        + (" FOR UPDATE OF j,a" if lock else ""), (assignment, reviewer, binding)).fetchone()
    if not row:
        raise ValueError("review_assignment_not_found")
    return row


def manifest(row):
    p = row["package"]
    github = {"reviewer_github_uid":row["reviewer_github_uid"]} if row["reviewer_github_uid"] is not None else {}
    if "github_pr" in p:
        github["github_pr"]=p["github_pr"]
    return {**github,"protocol":"ai4s-lean-review-v2" if row["bind_source_certificate"] else "ai4s-lean-review-v1", "assignment_id":str(row["id"]), "review_id":str(row["job_id"]),
            "reviewer_id":str(row["reviewer"]), "binding_id":str(row["binding_id"]), "pool":row["pool"],
            "mode":row["mode"], "task_id":p["task_id"], "kind":row["kind"], "module":p["module"], "file":p["file"],
            "statement_sha256":p["statement_sha256"], "source_sha256":row["source_sha256"],
            "kproof_sha256":row["kproof_sha256"] if row["mode"]=="certificate" or row["bind_source_certificate"] else None,
            "environment_sha256":row["environment_sha256"], "verifier_sha256":row["verifier_sha256"],
            "expires_at":row["expires_at"].isoformat()}


def claim(reviewer, binding, environment, source_match=False):
    with connection() as conn:
        db = conn.cursor(row_factory=dict_row)
        db.execute("SELECT pg_advisory_xact_lock(hashtextextended(%s,0))",("review-claim:"+str(reviewer),))
        member = worker(db, reviewer)
        quality = review_quality.worker_status(db,reviewer)
        if quality["state"] in ("paused","retired"):
            return {"state":"review_worker_"+quality["state"]}
        recovering = quality["state"]=="requalifying"
        recovery_id = quality.get("recovery_id") if recovering else None
        if recovering and not review_quality.can_recover(db,quality,binding,environment):
            return {"state":"review_worker_fresh_attestation_required"}
        assigned = db.execute("""SELECT a.id FROM lean_review_assignments a JOIN lean_review_jobs j ON j.id=a.job_id
            WHERE a.reviewer=%s AND a.binding_id=%s AND j.environment_sha256=%s
            AND ((j.phase='reviewing' AND a.control_expected IS NULL AND NOT %s)
                 OR (a.control_expected IS NOT NULL AND a.control_recovery_id IS NOT DISTINCT FROM %s))
            AND a.expires_at>now() AND a.receipt IS NULL AND a.public_key=%s AND a.verifier_sha256=%s
            AND (NOT a.bind_source_certificate OR %s) AND a.pool=%s AND a.mode=%s ORDER BY a.expires_at LIMIT 1""",
            (reviewer,binding,environment,recovering,recovery_id,member["public_key"],member["verifier_sha256"],
             source_match,member["pool"],member["mode"])).fetchone()
        if not assigned:
            case = review_quality.choose_case(db,reviewer,binding,environment,member,source_match,quality)
            if case:
                assigned = db.execute("""INSERT INTO lean_review_assignments
                    (id,job_id,reviewer,binding_id,pool,mode,public_key,verifier_sha256,bind_source_certificate,
                     reviewer_github_uid,expires_at,control_expected,control_recovery_id)
                    VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,now()+interval '90 minutes',%s,%s) RETURNING id""",
                    (uuid.uuid4(),case["id"],reviewer,binding,member["pool"],member["mode"],member["public_key"],
                     member["verifier_sha256"],case["bind_source_certificate"],
                     case["github_uid"] if case["web_submission_id"] else None,case["expected"],recovery_id)).fetchone()
        if not assigned and recovering:
            return {"state":"review_worker_qualification_case_unavailable"}
        if not assigned:
            job = db.execute("""SELECT j.id,j.deadline,j.web_submission_id,j.kproof_sha256 IS NOT NULL AS has_certificate FROM lean_review_jobs j
                CROSS JOIN LATERAL (
                    SELECT count(*) AS slots,
                           bool_or(a.mode='source') AS has_source
                    FROM lean_review_assignments a LEFT JOIN lean_review_workers w ON w.owner=a.reviewer
                    AND w.enabled AND w.public_key=a.public_key AND w.pool=a.pool AND w.mode=a.mode
                    AND w.verifier_sha256=a.verifier_sha256
                    LEFT JOIN lean_review_worker_quality q ON q.owner=a.reviewer
                    WHERE a.job_id=j.id AND a.control_expected IS NULL AND (a.receipt->>'verdict' IN ('passed','failed')
                          OR (a.receipt IS NULL AND w.owner IS NOT NULL AND a.expires_at>now() AND coalesce(q.state,'active')='active'))
                ) occupancy
                WHERE occupancy.slots<3
                AND (%s='source' OR occupancy.has_source OR occupancy.slots<2)
                AND j.phase='reviewing' AND j.deadline>now() AND j.owner IS DISTINCT FROM %s AND j.environment_sha256=%s
                AND (j.web_submission_id IS NULL OR EXISTS (SELECT 1 FROM github_verified_bindings vb
                    JOIN goldbach_links l ON l.github_uid=vb.github_uid WHERE vb.binding_id=%s AND l.owner=%s
                    AND l.github_uid<>j.contributor_uid))
                AND (%s='source' OR j.kproof_sha256 IS NOT NULL)
                AND (NOT j.require_source_match OR %s<>'source' OR %s)
                AND NOT EXISTS (SELECT 1 FROM lean_review_assignments a
                    LEFT JOIN lean_review_worker_quality q ON q.owner=a.reviewer WHERE a.job_id=j.id AND a.control_expected IS NULL AND
                    (a.reviewer=%s OR (a.pool=%s AND (a.receipt->>'verdict' IN ('passed','failed')
                    OR (a.receipt IS NULL AND a.expires_at>now() AND coalesce(q.state,'active')='active')))))
                ORDER BY j.created_at LIMIT 1 FOR UPDATE OF j SKIP LOCKED""",
                (member["mode"],reviewer,environment,binding,reviewer,member["mode"],member["mode"],source_match,reviewer,member["pool"])).fetchone()
            if not job:
                return {"state":"no_available_review"}
            github_uid=None
            if job["web_submission_id"]:
                github_uid=db.execute("SELECT github_uid FROM github_verified_bindings WHERE binding_id=%s FOR SHARE",
                                      (binding,)).fetchone()["github_uid"]
                if db.execute("""SELECT 1 FROM lean_review_assignments WHERE job_id=%s AND reviewer_github_uid=%s
                    AND (receipt->>'verdict' IN ('passed','failed') OR (receipt IS NULL AND expires_at>now()))""",
                    (job["id"],github_uid)).fetchone():
                    return {"state":"no_available_review"}
            assigned = db.execute("""INSERT INTO lean_review_assignments
                (id,job_id,reviewer,binding_id,pool,mode,public_key,verifier_sha256,bind_source_certificate,reviewer_github_uid,expires_at)
                VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,least(%s,now()+interval '90 minutes')) RETURNING id""",
                (uuid.uuid4(),job["id"],reviewer,binding,member["pool"],member["mode"],
                 member["public_key"],member["verifier_sha256"],source_match and member["mode"]=="source" and bool(job["has_certificate"]),github_uid,job["deadline"])).fetchone()
        row = review_row(db,assigned["id"],reviewer,binding)
        check_active(db,row,reviewer,environment)
        data = manifest(row)
    url = f"/artifacts/reviews/{data['assignment_id']}"
    return {"state":"assigned", "manifest":data, "statement":row["package"]["statement"], "imports":row["package"].get("imports",[]),
            **({} if row["control_expected"] else compilation_report(row["peak_memory_bytes"])),
            "environment":row["environment"], "web_certificate_size":row["web_certificate_size"] if row["mode"]=="certificate" else None, "source_download":url+"/source",
            "kproof_download":url+"/kproof" if data["mode"]=="certificate" and data["kproof_sha256"] else None}


def check_active(db, row, reviewer, environment):
    member = worker(db, reviewer)
    quality = review_quality.worker_status(db,reviewer)
    control = row["control_expected"] is not None
    if quality["state"] in ("paused","retired"):
        raise ValueError("review_worker_"+quality["state"])
    if quality["state"]=="requalifying":
        if not control or row["control_recovery_id"]!=quality["recovery_id"]:
            raise ValueError("review_worker_requalification_required")
        if not review_quality.can_recover(db,quality,row["binding_id"],environment):
            raise ValueError("review_worker_fresh_attestation_required")
    elif control and row["control_recovery_id"] is not None:
        raise ValueError("review_assignment_closed")
    if row["web_submission_id"] and not db.execute("""SELECT 1 FROM github_verified_bindings b
            JOIN goldbach_links l ON l.github_uid=b.github_uid WHERE b.binding_id=%s AND l.owner=%s AND l.github_uid<>%s AND l.github_uid=%s""",
            (row["binding_id"],reviewer,row["contributor_uid"],row["reviewer_github_uid"])).fetchone():
        raise ValueError("web_review_independent_identity_required")
    if any(member[k] != row[k] for k in ("mode","pool","public_key","verifier_sha256")):
        raise ValueError("review_assignment_worker_changed")
    if row["environment_sha256"] != environment:
        raise ValueError("review_assignment_environment_changed")
    if (not control and row["phase"]!="reviewing") or row["receipt"] or not db.execute(
            "SELECT 1 FROM lean_review_assignments WHERE id=%s AND expires_at>now()", (row["id"],)).fetchone():
        raise ValueError("review_assignment_closed")


def download(reviewer, binding, environment, assignment, artifact):
    with connection() as conn:
        db = conn.cursor(row_factory=dict_row)
        row = review_row(db,assignment,reviewer,binding)
        check_active(db,row,reviewer,environment)
        if artifact=="source":
            label, limit = row["source_version"],goldbach.MAX_LEAN_SIZE
        elif artifact=="kproof" and row["mode"]=="certificate" and row["kproof_sha256"]:
            label, limit = row["kproof_version"],artifacts.MAX_SIZE
        else:
            raise ValueError("review_artifact_not_found")
    if row["web_submission_id"]:
        import web_review
        return web_review.read_input(row["web_submission_id"],artifact)
    return artifacts.read_file(row["owner"],label,max_size=limit)


def review_votes(cursor, job_id, *, include_signatures=False):
    # Each row was verified using the member's enrolled key when received.
    rows = cursor.execute("""SELECT a.id::text AS assignment_id,a.reviewer::text AS reviewer,
        a.receipt AS signed_receipt,encode(a.signature,'hex') AS signature,
        a.reviewer_github_uid,encode(a.public_key,'hex') AS signer,a.pool,a.mode,a.bind_source_certificate,
        a.receipt->>'evidence_sha256' AS evidence_sha256,a.receipt->>'verdict' AS verdict
        FROM lean_review_assignments a JOIN lean_review_jobs j ON j.id=a.job_id
        WHERE a.job_id=%s AND a.reviewer IS DISTINCT FROM j.owner AND a.signature IS NOT NULL
        AND a.control_expected IS NULL
        AND a.receipt->>'verdict' IN ('passed','failed') ORDER BY a.pool,a.id""",(job_id,)).fetchall()
    if not include_signatures:
        for vote in rows:
            del vote["signed_receipt"], vote["signature"]
    return rows


def decide_reviews(decisions, require_match=False):
    if len(decisions)<3:
        return None
    if len(decisions)!=3 or any(len({v[k] for v in decisions})!=3 for k in ("reviewer","pool","signer")):
        return "fallback_blocked","reviewers_not_independent"
    github=[v.get("reviewer_github_uid") for v in decisions]
    if any(uid is not None for uid in github) and (None in github or len(set(github))!=3):
        return "fallback_blocked","reviewers_not_independent"
    if all(v["verdict"]=="failed" for v in decisions):
        return "fallback_blocked","pool_rejected"
    if any(v["verdict"]!="passed" for v in decisions):
        return "fallback_blocked","pool_disagreed"
    if not any(v["mode"]=="source" and (not require_match or v["bind_source_certificate"]) for v in decisions):
        return "fallback_blocked","source_replay_missing"
    return "pool_passed","pool_passed"


def approval_for_upload(db, owner, claim_id, expected):
    cursor = db.cursor(row_factory=dict_row)
    job = cursor.execute("""SELECT * FROM lean_review_jobs WHERE owner=%s AND claim_id=%s""",
                         (owner,claim_id)).fetchone()
    if (not job or job["phase"] not in ("pool_passed","fallback_sent")
            or artifacts.submission_key(job["request_id"],job["source_version"],job["kproof_version"],job["agent"])!=expected
            or decide_reviews(review_votes(cursor,job["id"]),job["require_source_match"])!=("pool_passed","pool_passed")):
        raise ValueError("three_unanimous_reviews_required")


def record(reviewer, binding, environment, assignment, verdict, evidence_sha256, signature, rebuilt_kproof_sha256=""):
    if verdict not in {"passed","failed","execution_error"} or not SHA256.fullmatch(evidence_sha256) or not re.fullmatch(
            r"[a-f0-9]{128}",signature):
        raise ValueError("invalid_review_receipt")
    signed = bytes.fromhex(signature)
    with connection() as conn:
        db = conn.cursor(row_factory=dict_row)
        row = review_row(db,assignment,reviewer,binding,lock=True)
        receipt = {**manifest(row), "verdict":verdict, "evidence_sha256":evidence_sha256}
        if row["bind_source_certificate"]:
            if rebuilt_kproof_sha256 and not SHA256.fullmatch(rebuilt_kproof_sha256):
                raise ValueError("invalid_rebuilt_certificate_digest")
            if verdict=="passed" and rebuilt_kproof_sha256 != row["kproof_sha256"]:
                raise ValueError("source_certificate_digest_mismatch")
            receipt["rebuilt_kproof_sha256"] = rebuilt_kproof_sha256
        elif rebuilt_kproof_sha256:
            raise ValueError("unexpected_rebuilt_certificate_digest")
        if row["receipt"] is not None:
            if row["receipt"]!=receipt or row["signature"]!=signed:
                raise ValueError("review_receipt_conflict")
            state = "reviewing" if row["control_expected"] else review_state(row["phase"],row["activity_id"] is not None)
            return {"review_id":str(row["job_id"]), "stored":False, "state":state}
        check_active(db,row,reviewer,environment)
        try:
            Ed25519PublicKey.from_public_bytes(row["public_key"]).verify(signed,canonical_receipt(receipt))
        except InvalidSignature as exc:
            raise ValueError("invalid_review_signature") from exc
        db.execute("UPDATE lean_review_assignments SET receipt=%s,signature=%s WHERE id=%s",
                   (Jsonb(receipt),signed,assignment))
        if row["control_expected"]:
            review_quality.record_comparison(db,row,row["control_expected"],verdict)
            return {"review_id":str(row["job_id"]),"stored":True,"state":"reviewing"}
        db.execute("""INSERT INTO lean_review_contributions(assignment_id,points_per_correct_review)
            SELECT %s, points_per_correct_review FROM lean_review_policy WHERE singleton ON CONFLICT DO NOTHING""",
                   (assignment,))
        phase = "reviewing"
        if verdict!="execution_error":
            decisions = review_votes(db,row["job_id"])
            decision = decide_reviews(decisions,row["require_source_match"])
            if decision:
                phase, reason = decision
                acceptance = Jsonb([d for d in decisions if d["verdict"]=="passed"]) if phase=="pool_passed" else None
                db.execute("UPDATE lean_review_jobs SET phase=%s,reason=%s,acceptance=%s WHERE id=%s",
                           (phase,reason,acceptance,row["job_id"]))
                rate = db.execute("SELECT audit_sample_percent FROM lean_review_policy WHERE singleton").fetchone()["audit_sample_percent"]
                if rate and secrets.randbelow(100)<rate:
                    from lean_audit import schedule
                    schedule(db,row["job_id"])
    return {"review_id":str(row["job_id"]), "stored":True, "state":review_state(phase,row["activity_id"] is not None)}


def settle_comparable_ci_receipt(db, receipt):
    """Settle only the signed member stage that the same formal CI attempt checked."""
    stages = receipt.get("verification_stages") or {}
    comparisons = {"passed":"passed", "rejected":"failed"}
    source, certificate = (comparisons.get(stages.get(stage)) for stage in ("source","kproof"))
    if source is None and certificate is None:
        return
    db.execute("""WITH formal(mode,verdict) AS (VALUES ('source',%s::text),('certificate',%s::text))
        INSERT INTO lean_review_credit_settlements(assignment_id,run_id,run_attempt,points)
        SELECT a.id,r.run_id,r.run_attempt,
               CASE WHEN a.receipt->>'verdict'=f.verdict THEN l.points_per_correct_review ELSE 0 END
        FROM goldbach_ci_receipts r
        LEFT JOIN goldbach_submissions s ON s.upstream_id=r.legacy_id
        JOIN lean_review_jobs j ON r.direct_id=j.direct_submission_id OR r.web_id=j.web_submission_id
            OR (s.claim_id=j.claim_id AND s.proof_sha256=j.source_sha256 AND
                s.source_version=j.source_version AND s.kproof_version=j.kproof_version)
        JOIN lean_review_assignments a ON a.job_id=j.id
        JOIN lean_review_contributions l ON l.assignment_id=a.id
        JOIN formal f ON f.mode=a.mode AND f.verdict IS NOT NULL
        WHERE r.run_id=%s AND r.run_attempt=%s AND NOT a.bind_source_certificate
            AND NOT EXISTS (SELECT 1 FROM lean_review_audits x WHERE x.job_id=j.id)
            AND l.points_per_correct_review IS NOT NULL AND a.signature IS NOT NULL
            AND a.receipt->>'verdict' IN ('passed','failed') ON CONFLICT DO NOTHING""",
        (source,certificate,receipt["run_id"],receipt["run_attempt"]))


def contributions(reviewer, before=0, limit=25):
    if not 0 <= before < 2**63 or not 1 <= limit <= 100:
        raise ValueError("invalid_page")
    with connection() as db:
        rows = db.cursor(row_factory=dict_row).execute("""SELECT l.seq,a.id AS assignment_id,
            a.job_id AS review_id,a.mode,a.receipt->>'verdict' AS member_verdict,
            j.source_sha256,j.kproof_sha256,coalesce(s.upstream_id,j.direct_submission_id,j.web_submission_id) AS submission_id,coalesce(lower(cr.receipt->>'verdict'),s.status->>'state') AS ci_state,
            coalesce(cr.receipt->>'run_id',s.status->>'run_id') AS run_id, coalesce(cr.receipt->'verification_stages',s.status->'verification_stages') AS verification_stages,
            a.bind_source_certificate,c.points AS awarded_points,c.run_id AS settlement_run_id,
            c.run_attempt AS settlement_attempt,c.audit_id AS settlement_audit_id,x.result AS audit_result
            FROM lean_review_contributions l JOIN lean_review_assignments a ON a.id=l.assignment_id
            JOIN lean_review_jobs j ON j.id=a.job_id
            LEFT JOIN goldbach_submissions s ON s.claim_id=j.claim_id AND s.proof_sha256=j.source_sha256
                AND s.source_version=j.source_version AND s.kproof_version=j.kproof_version
            LEFT JOIN lean_review_credit_settlements c ON c.assignment_id=a.id
            LEFT JOIN lean_review_audits x ON x.job_id=j.id
            LEFT JOIN LATERAL (SELECT receipt FROM goldbach_ci_receipts WHERE direct_id=j.direct_submission_id
                OR web_id=j.web_submission_id OR legacy_id=s.upstream_id
                ORDER BY run_id DESC,run_attempt DESC LIMIT 1) cr ON true
            WHERE a.reviewer=%s AND (%s=0 OR l.seq<%s) ORDER BY l.seq DESC LIMIT %s""",
            (reviewer,before,before,limit+1)).fetchall()
    records = []
    from lean_audit import comparable_outcomes

    for row in rows[:limit]:
        stages = row["verification_stages"] or {}
        stage = stages.get("kproof" if row["mode"]=="certificate" else "source")
        formal = {"passed":"passed","rejected":"failed"}.get(stage)
        # A source+certificate review also compares the rebuilt certificate bytes.
        # Separate successful checks of each artifact do not attest that comparison.
        if row["bind_source_certificate"]:
            formal = None
        eligible_verdict = row["member_verdict"] in {"passed","failed"}
        audit_verdict = comparable_outcomes(row.pop("audit_result")).get((row["mode"],row["bind_source_certificate"]))
        points = row["awarded_points"]
        state = ("credited" if points else "no_award") if points is not None else (
            "pending" if eligible_verdict else "execution_error")
        records.append({**row,"assignment_id":str(row["assignment_id"]),"review_id":str(row["review_id"]),
                        "matches_ci":row["member_verdict"]==formal if formal and eligible_verdict else None,
                        "matches_authoritative_audit":row["member_verdict"]==audit_verdict if audit_verdict and eligible_verdict else None,
                        "settlement_state":state})
    return {"receipts":records, "next_before":records[-1]["seq"] if len(rows)>limit else None}


def status(owner, claim_id):
    with connection() as conn:
        db = conn.cursor(row_factory=dict_row)
        job = db.execute("SELECT * FROM lean_review_jobs WHERE owner=%s AND (claim_id=%s OR activity_id=%s)",(owner,claim_id,claim_id)).fetchone()
        if not job:
            return goldbach.status(owner,claim_id)
        view = result(db,job)
    if job["activity_id"] is not None:
        return view
    if job["phase"] in {"pool_passed","fallback_sent"}:
        try:
            upstream = goldbach.status(owner,claim_id)
        except goldbach.DeskError:
            return {**view, "main_site_refresh_failed":True}
        if "submitting_binding_id" in upstream:
            view["main_site"] = upstream
            view["verdict"] = upstream["verdict"]
    return view


def sync_main_ci():
    with connection() as conn:
        db = conn.cursor(row_factory=dict_row)
        db.execute("""UPDATE lean_review_jobs SET phase='fallback_blocked',reason='no_quorum_before_deadline'
            WHERE phase='reviewing' AND deadline<=now()""")
        row = db.execute("""WITH next_job AS (SELECT id FROM lean_review_jobs WHERE claim_id IS NOT NULL AND phase='pool_passed'
            AND (fallback_attempt_at IS NULL OR fallback_attempt_at<now()-interval '2 minutes')
            ORDER BY fallback_attempt_at NULLS FIRST LIMIT 1 FOR UPDATE SKIP LOCKED)
            UPDATE lean_review_jobs j SET fallback_attempt_at=now() FROM next_job n WHERE j.id=n.id RETURNING j.*""").fetchone()
    if not row:
        return {"main_ci_sent":0}
    error = None
    try:
        with connection() as conn:
            approval_for_upload(conn,row["owner"],row["claim_id"],artifacts.submission_key(
                row["request_id"],row["source_version"],row["kproof_version"],row["agent"]))
        answer = goldbach.submit(row["owner"],row["binding_id"],row["claim_id"],row["source_version"],
                                row["kproof_version"],row["request_id"],row["agent"])
        if answer["uploaded"]:
            phase = "fallback_sent"
        elif answer["state"] in goldbach.TERMINAL:
            phase,error = "fallback_blocked","goldbach_"+answer["state"]
        else:
            phase,error = row["phase"],"goldbach_upload_unconfirmed"
    except (ValueError,artifacts.StorageUnavailable) as exc:
        error = str(exc)
        if not re.fullmatch(r"[a-z0-9_]{1,100}",error):
            error = "goldbach_main_ci_unavailable"
        phase = ("fallback_blocked" if error in {"three_unanimous_reviews_required","goldbach_lease_expired","goldbach_lease_released",
                 "goldbach_lease_completed","goldbach_invalid_lease","goldbach_invalid_kproof_format"} else row["phase"])
    with connection() as db:
        db.execute("UPDATE lean_review_jobs SET phase=%s,fallback_error=%s WHERE id=%s",(phase,error,row["id"]))
    return {"main_ci_sent":int(phase=="fallback_sent"),"state":REVIEW_STATE[phase]}


def grace_roster(desk, gaps, cutoff):
    if (not isinstance(desk, str) or not re.fullmatch(r"[a-z0-9-]{1,64}", desk)
            or not isinstance(gaps, list) or not 1 <= len(gaps) <= 64
            or any(not isinstance(gap, str) or not re.fullmatch(r"L-[A-Za-z0-9_.-]{1,160}", gap) for gap in gaps)
            or type(cutoff) is not int or not 0 < cutoff < 253402300799):
        raise ValueError("invalid_grace_roster")
    with connection() as db:
        for gap in sorted(set(gaps)):
            db.execute("SELECT pg_advisory_xact_lock(hashtextextended(%s,0))", (f"grace-roster:{desk}:{gap}",))
        if db.execute("SELECT clock_timestamp()<to_timestamp(%s)", (cutoff,)).fetchone()[0]:
            raise ValueError("grace_window_still_open")
        ids = db.execute("""SELECT j.direct_submission_id FROM lean_review_jobs j
            JOIN ai4s_task_work a ON a.id=j.activity_id
            WHERE a.desk=%s AND a.task_id=ANY(%s) AND j.created_at<to_timestamp(%s)
              AND ((j.phase='reviewing' AND j.deadline>clock_timestamp()) OR j.phase='pool_passed')
              AND NOT EXISTS (SELECT 1 FROM goldbach_ci_receipts r
                    WHERE r.direct_id=j.direct_submission_id AND r.receipt->>'verdict' IN ('REJECTED','ERROR'))
            ORDER BY j.direct_submission_id LIMIT 3001""", (desk,gaps,cutoff)).fetchall()
    if len(ids) > 3000:
        raise ValueError("grace_roster_capacity")
    return {"pending":[row[0] for row in ids]}


def ci_delivery(data):
    """Authenticated CI control plane. The worker acknowledges only locally durable input."""
    if isinstance(data, dict) and data.keys() == {"action","desk","gaps","closes_at"} and data["action"] == "grace_roster":
        return grace_roster(data["desk"],data["gaps"],data["closes_at"])
    if data == {"action":"lease"}:
        with connection() as conn:
            db = conn.cursor(row_factory=dict_row)
            db.execute("""UPDATE lean_review_jobs SET phase='fallback_blocked',reason='no_quorum_before_deadline'
                WHERE activity_id IS NOT NULL AND phase='reviewing' AND deadline<=now()""")
            row = db.execute("""SELECT j.*,a.package,a.desk FROM lean_review_jobs j
                JOIN ai4s_task_work a ON a.id=j.activity_id WHERE j.phase='pool_passed'
                AND j.ci_received_at IS NULL AND (j.ci_lease_until IS NULL OR j.ci_lease_until<now())
                ORDER BY j.created_at,j.id LIMIT 1 FOR UPDATE OF j SKIP LOCKED""").fetchone()
            if not row:
                return {"job":None}
            votes = review_votes(db,row["id"],include_signatures=True)
            if decide_reviews(votes,row["require_source_match"])!=("pool_passed","pool_passed"):
                db.execute("UPDATE lean_review_jobs SET phase='fallback_blocked',reason='three_unanimous_reviews_required' WHERE id=%s",(row["id"],))
                return {"job":None}
            token = secrets.token_urlsafe(32)
            expiry = db.execute("""UPDATE lean_review_jobs SET ci_lease_digest=%s,
                ci_lease_until=now()+interval '10 minutes' WHERE id=%s RETURNING ci_lease_until""",
                (digest(token),row["id"])).fetchone()["ci_lease_until"]
            p = row["package"]
            descriptor = {field:p[field] for field in ("task_id","module","file","imports","statement","statement_sha256")}
            job = {**descriptor,"desk":row["desk"],"kind":"prove","submission_id":row["direct_submission_id"],
                   "source_sha256":row["source_sha256"],"kproof_sha256":row["kproof_sha256"],
                   "environment_sha256":row["environment_sha256"],"contributor_uid":row["contributor_uid"],
                   "contributor_handle":row["contributor_handle"],"review_id":str(row["id"]),
                   "submitted_at":int(row["created_at"].timestamp()),"agent":row["agent"],
                   "unanimous_reviews":votes,"review_outcome":row["phase"],"review_reason":row["reason"],"verification_mode":"full"}
            return {"job":job,"lease":token,"expires_at":expiry.isoformat()}
    if isinstance(data,dict) and set(data)=={"action","submission_id","lease"} and data["action"]=="ack":
        sid, token = data["submission_id"], data["lease"]
        if not valid_delivery_lease(sid, token):
            raise ValueError("invalid_ci_lease")
        with connection() as db:
            row = db.execute("""UPDATE lean_review_jobs SET ci_received_at=coalesce(ci_received_at,now())
                WHERE direct_submission_id=%s AND ci_lease_digest=%s AND
                (ci_received_at IS NOT NULL OR ci_lease_until>now()) RETURNING ci_received_at""",(sid,digest(token))).fetchone()
        if not row:
            raise ValueError("invalid_ci_lease")
        return {"submission_id":sid,"received_at":row[0].isoformat()}
    raise ValueError("invalid_ci_exchange")


def valid_delivery_lease(sid, token):
    return isinstance(sid,str) and goldbach.ID.fullmatch(sid) and isinstance(token,str) and re.fullmatch(r"[\w-]{43}",token,re.ASCII)


def ci_input(sid, token, part):
    if not valid_delivery_lease(sid,token) or part not in ("source","kproof"):
        raise ValueError("invalid_ci_lease")
    with connection() as db:
        row = db.execute("""SELECT owner,source_version,kproof_version FROM lean_review_jobs
            WHERE direct_submission_id=%s AND ci_lease_digest=%s AND ci_received_at IS NULL
            AND ci_lease_until>now()""",(sid,digest(token))).fetchone()
    if not row:
        raise ValueError("invalid_ci_lease")
    return artifacts.read_file(row[0],row[1] if part=="source" else row[2],
                               max_size=goldbach.MAX_LEAN_SIZE if part=="source" else artifacts.MAX_SIZE)
