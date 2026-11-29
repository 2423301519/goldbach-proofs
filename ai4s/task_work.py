"""AI4S work declarations and just-in-time Goldbach submission."""

import hashlib
import json
import secrets
import time
import uuid

from psycopg.errors import LockNotAvailable
from psycopg.rows import dict_row
from psycopg.types.json import Jsonb

import artifacts
import goldbach
import lean_review
import task_reminders
from collaboration import connection
from integrations import REFERENCE

BOARD_DESK = "ai4s-board"

ACTIVITY = f"""SELECT a.*, c.id AS official_claim_id, j.activity_id AS direct_review_activity,j.direct_submission_id, c.package AS official_package, c.released,
    j.id IS NOT NULL OR s.claim_id IS NOT NULL AS submitted,
    r.id AS reminder_id, r.last_state AS reminder_state, r.last_report_at,r.progress_summary,
    r.last_report_at < now()-make_interval(mins=>{task_reminders.INTERVAL_MINUTES + task_reminders.REPORT_GRACE_MINUTES}) AS report_overdue
    FROM ai4s_task_work a
    LEFT JOIN goldbach_claims c ON c.owner=a.owner AND c.request_id=a.id
    LEFT JOIN lean_review_jobs j ON j.claim_id=c.id OR j.activity_id=a.id
    LEFT JOIN goldbach_submissions s ON s.claim_id=c.id
    LEFT JOIN ai4s_task_reminders r ON r.activity_id=a.id """


def activity(db, owner, activity_id, *, lock=False):
    try:
        return db.cursor(row_factory=dict_row).execute(
            ACTIVITY + "WHERE a.owner=%s AND a.id=%s " + ("FOR UPDATE OF a NOWAIT" if lock else ""),
            (owner, activity_id)).fetchone()
    except LockNotAvailable as exc:
        raise ValueError("ai4s_task_work_request_in_progress") from exc


def view(row):
    if row["submitted"]:
        state = "submitted"
    elif row["ended_at"]:
        state = "stopped"
    elif row["direct_request_id"] and not row["reminder_id"]:
        state = "submission_pending"
    elif not row["last_report_at"]:
        state = "awaiting_reminder"
    elif row["report_overdue"]:
        state = "report_overdue"
    else:
        state = row["reminder_state"]
    board = row["desk"] == BOARD_DESK
    return {**row["package"], "desk": row["desk"], "kind": "project_task" if board else row["package"].get("kind","prove"),
            "work_no": artifacts.work_label(row["work_no"]) if row["work_no"] else None,
            "activity_id": str(row["id"]), "claim_id": str(row["id"]),
            "official_claim_id": str(row["official_claim_id"]) if row["official_claim_id"] else None,
            "state": state, "started_at":row["started_at"].isoformat() if row["started_at"] else None,
            "progress_summary":row["progress_summary"],
            "reminder_id": str(row["reminder_id"]) if row["reminder_id"] else None,
            "last_report_at": row["last_report_at"].isoformat() if row["last_report_at"] else None,
            "updated_at": row["updated_at"].isoformat(),
            "repository": None if board else REFERENCE["repository"]}


def for_kind(package, kind):
    if kind == "prove":
        return package
    if kind != "refute":
        raise ValueError("invalid_submission_kind")
    suffix = hashlib.sha256(package["task_id"].encode()).hexdigest()[:24]
    module = "Conjectures.Cuts.Refute" + suffix
    return {**package, "kind":kind, "module":module, "file":"lean/" + module.replace(".", "/") + ".lean"}


def declare(owner, desk, package, reminder_id, *, project_id="goldbach", board_task_id=None):
    task_id, digest = package["task_id"], package["statement_sha256"]
    with connection() as db:
        # Serialize starts for this member, including attempts to restart a changed statement.
        db.execute("SELECT id FROM participants WHERE id=%s FOR NO KEY UPDATE", (owner,))
        if board_task_id is not None:
            task = db.execute("SELECT state FROM ai4s_board_tasks WHERE id=%s AND project_id=%s FOR SHARE",
                              (board_task_id,project_id)).fetchone()
            if not task or task[0] != "open":
                raise ValueError("board_task_closed")
        try:
            existing = db.cursor(row_factory=dict_row).execute(
                ACTIVITY + """WHERE a.owner=%s AND a.desk=%s AND a.task_id=%s
                    AND a.ended_at IS NULL FOR UPDATE OF a NOWAIT""", (owner, desk, task_id)).fetchone()
        except LockNotAvailable as exc:
            raise ValueError("ai4s_task_work_request_in_progress") from exc
        if existing and (existing["statement_sha256"] != digest or existing["package"].get("kind","prove") != package.get("kind","prove")):
            raise ValueError("ai4s_task_work_statement_changed_stop_first")
        if not existing and board_task_id is not None and db.execute(
                "SELECT 1 FROM ai4s_works WHERE board_task_id=%s AND owner_id=%s",
                (board_task_id,owner)).fetchone():
            raise ValueError("board_task_work_already_ended")
        activity_id = existing["id"] if existing else uuid.uuid4()
        if not (existing and existing["submitted"]):
            if existing and existing["reminder_id"] not in (None, reminder_id):
                raise ValueError("ai4s_task_work_existing_reminder")
            task_reminders.eligible(db, owner, reminder_id, desk, task_id, activity_id)
        number = existing["work_no"] if existing else None
        if number is None:
            title = package["title"] if board_task_id else task_id
            number = artifacts.insert_work(db, owner, title, "", activity_id, project_id, board_task_id)[0]
        if existing:
            db.execute("UPDATE ai4s_task_work SET updated_at=now(),work_no=%s WHERE id=%s", (number,activity_id))
        else:
            db.execute("""INSERT INTO ai4s_task_work(id,owner,desk,task_id,statement_sha256,package,work_no)
                VALUES (%s,%s,%s,%s,%s,%s,%s)""",
                (activity_id,owner,desk,task_id,digest,Jsonb(package),number))
        if not (existing and existing["submitted"]):
            db.execute("""UPDATE ai4s_task_reminders SET activity_id=%s,last_state='working'
                WHERE id=%s AND activity_id IS NULL""", (activity_id, reminder_id))
        result = view(activity(db, owner, activity_id))
    artifacts.publish_number(artifacts.work_key(number))
    return result


WORKING_ACTIVITY_JOIN = """LEFT JOIN goldbach_claims c ON c.owner=a.owner AND c.request_id=a.id
    LEFT JOIN lean_review_jobs j ON j.claim_id=c.id OR j.activity_id=a.id
    LEFT JOIN goldbach_submissions s ON s.claim_id=c.id
    JOIN ai4s_task_reminders r ON r.activity_id=a.id"""
WORKING_ACTIVITY_CONDITION = """a.ended_at IS NULL AND j.id IS NULL AND s.claim_id IS NULL
    AND r.last_state='working' AND r.last_report_at>=now()-%s"""


def count_working(desk, task_ids):
    if not task_ids:
        return {}
    with connection() as db:
        return dict(db.execute(f"""SELECT a.task_id,count(DISTINCT a.owner)
            FROM ai4s_task_work a {WORKING_ACTIVITY_JOIN}
            WHERE a.desk=%s AND a.task_id=ANY(%s) AND {WORKING_ACTIVITY_CONDITION}
            GROUP BY a.task_id""", (desk, task_ids, task_reminders.FRESH_FOR)))


def list_working(desk, task_id):
    with connection() as db:
        rows = db.execute(f"""SELECT DISTINCT a.owner::text,p.username,g.handle,a.started_at,r.last_report_at,r.progress_summary
            FROM ai4s_task_work a {WORKING_ACTIVITY_JOIN}
            JOIN participants p ON p.id=a.owner
            LEFT JOIN goldbach_links g ON g.owner=a.owner
            WHERE a.desk=%s AND a.task_id=%s AND {WORKING_ACTIVITY_CONDITION}
            ORDER BY g.handle NULLS LAST,p.username,a.owner::text""",
                          (desk, task_id, task_reminders.FRESH_FOR)).fetchall()
    return [{"ai4s_user_id":owner,"display_name":handle or username,"github_handle":handle,
             "started_at":start.isoformat() if start else None,"last_report_at":last.isoformat(),"progress_summary":summary,
             "observed_seconds":max(0,int((last-start).total_seconds())) if start else None}
            for owner,username,handle,start,last,summary in rows]


def my_activity(owner, desk, limit, offset):
    with connection() as db:
        rows = db.cursor(row_factory=dict_row).execute(
            ACTIVITY + """WHERE a.owner=%s AND a.desk<>%s AND (%s='' OR a.desk=%s)
                ORDER BY a.updated_at DESC,a.id LIMIT %s OFFSET %s""",
            (owner, BOARD_DESK, desk, desk, limit + 1, offset)).fetchall()
    return {"task_work": [view(row) for row in rows[:limit]],
            "task_work_next_offset": offset + limit if len(rows) > limit else None}


def previous_claim(owner, desk, candidates, kind, request_id):
    """Replay already-issued pre-upgrade receipts using their original request ID."""
    with connection() as db:
        row = db.execute("""SELECT c.id,c.desk,c.kind,c.candidates,c.handle,c.package,c.released
            FROM goldbach_claims c WHERE c.owner=%s AND c.request_id=%s
            AND NOT EXISTS (SELECT 1 FROM ai4s_task_work a WHERE a.owner=c.owner AND a.id=c.request_id)""",
            (owner, request_id)).fetchone()
    if not row:
        return None
    claim_id, actual_desk, actual_kind, actual_candidates, handle, package, released = row
    if (desk, kind, candidates) != (actual_desk, actual_kind, actual_candidates):
        raise ValueError("goldbach_claim_request_conflict")
    if package is None:
        raise ValueError("legacy_goldbach_claim_receipt_pending")
    return {"claim_id": str(claim_id), "desk": desk, "kind": kind, "github_handle": handle,
            "state": "released" if released else "claimed", "repository": REFERENCE["repository"], **package}


def claim_at_submission(owner, binding, desk, task_id, activity_id, kind="prove"):
    args = owner, binding, desk, [task_id], kind, activity_id
    try:
        return goldbach.claim(*args)
    except goldbach.DeskError as exc:
        unavailable = exc.http_status == 503
        response_lost = str(exc) == "goldbach_upstream_unavailable" or exc.http_status in {502, 504}
        if not (unavailable or response_lost):
            raise
        time.sleep(1 + secrets.randbelow(2001) / 1000)
        if response_lost:
            goldbach.check_claim_before_retry(owner, activity_id)
        return goldbach.claim(*args)


def completed_digest(work_no, desk, task_id, statement_sha256, source, certificate, agent, peak_memory_bytes=None, kind="prove"):
    inputs = [artifacts.work_number(work_no), desk, task_id, statement_sha256,
              artifacts.fixed_number(source), artifacts.fixed_number(certificate) if certificate else None, agent]
    if kind != "prove":
        inputs.append(kind)
    if peak_memory_bytes is not None:
        inputs.append(peak_memory_bytes)
    return hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()


def find_completed_submission(db, owner, request_id, digest):
    saved = db.execute("""SELECT id,direct_request_digest FROM ai4s_task_work
                          WHERE owner=%s AND direct_request_id=%s""",(owner, request_id)).fetchone()
    if saved and saved[1] != digest:
        raise ValueError("request_id_conflict")
    return saved[0] if saved else None


def reserve_completed_submission(owner, binding, work_no, desk, package, source, certificate, request_id, digest):
    number = artifacts.work_number(work_no)
    with connection() as db:
        db.execute("SELECT id FROM participants WHERE id=%s FOR NO KEY UPDATE",(owner,))
        existing = find_completed_submission(db, owner, request_id, digest)
        if existing:
            return existing
        work = artifacts.owned_work(db,owner,number,lock=True)
        if work[4] != "goldbach":
            raise ValueError("goldbach_project_work_required")
        lean_review.submission_inputs(db,owner,package,source,certificate)
        for label in filter(None, (source, certificate)):
            file_number, _ = artifacts.fixed_number(label)
            if not db.execute("SELECT 1 FROM ai4s_files WHERE number=%s AND work_no=%s",
                              (file_number,number)).fetchone():
                raise ValueError("proof_artifacts_must_belong_to_work")
        if lean_review.direct_intake_enabled() and certificate and package.get("kind","prove")=="prove":
            lean_review.verified_contributor(db,owner,binding)
        else:
            goldbach.contributor_pass(db,goldbach.box(),owner)
        row = db.execute("""SELECT id,work_no,desk,task_id,statement_sha256,ended_at,direct_request_id,coalesce(package->>'kind','prove')
            FROM ai4s_task_work a WHERE owner=%s AND NOT EXISTS (SELECT 1 FROM ai4s_task_work successor WHERE successor.supersedes=a.id) AND (work_no=%s OR
            (desk=%s AND task_id=%s AND ended_at IS NULL)) FOR UPDATE""",
            (owner,number,desk,package["task_id"])).fetchall()
        if row:
            if len(row)!=1 or row[0][1:5] != (number,desk,package["task_id"],package["statement_sha256"]) or any(row[0][5:7]) or row[0][7]!=package.get("kind","prove"):
                raise ValueError("use_existing_activity_or_new_goldbach_work")
            ident = row[0][0]
            db.execute("""UPDATE ai4s_task_work SET direct_request_id=%s,direct_request_digest=%s
                WHERE id=%s""",(request_id,digest,ident))
        else:
            ident = uuid.uuid4()
            db.execute("""INSERT INTO ai4s_task_work(id,owner,desk,task_id,statement_sha256,package,work_no,
                direct_request_id,direct_request_digest) VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s)""",
                (ident,owner,desk,package["task_id"],package["statement_sha256"],Jsonb(package),number,request_id,digest))
        return ident


def submit(owner, binding, activity_id, source_version, kproof_version, request_id, agent, peak_memory_bytes=None):
    lean_review.validate_peak_memory(peak_memory_bytes)
    with connection() as db:
        row = activity(db, owner, activity_id, lock=True)
        if row is None:
            return lean_review.queue(owner, binding, activity_id, source_version, kproof_version, request_id, agent,
                                     peak_memory_bytes)
        if row["desk"] == BOARD_DESK:
            raise ValueError("goldbach_task_required")
        if row["ended_at"] and not row["submitted"]:
            raise ValueError("ai4s_task_work_stopped")

        if row["direct_request_id"]:
            digest = completed_digest(artifacts.work_label(row["work_no"]), row["desk"], row["task_id"],
                                      row["statement_sha256"], source_version, kproof_version, agent, peak_memory_bytes, row["package"].get("kind","prove"))
            if row["direct_request_id"] != request_id or row["direct_request_digest"] != digest:
                raise ValueError("request_id_conflict")

        if row["supersedes"]:
            request_id = uuid.uuid5(row["id"], str(request_id))
        official = row["official_claim_id"]
        if row["direct_review_activity"] or (lean_review.direct_intake_enabled() and not official and kproof_version and row["package"].get("kind","prove")=="prove"):
            result = lean_review.queue_activity(db,row,binding,source_version,kproof_version,request_id,agent,peak_memory_bytes)
            return {**result,"activity_id":str(activity_id),"official_claim_id":None,
                    "work_no":artifacts.work_label(row["work_no"]),"desk":row["desk"],"task_id":row["task_id"]}
        if not row["submitted"]:
            package = row["package"]
            if any(not goldbach.AGENT_LABEL.fullmatch(label) for label in agent.values()):
                raise ValueError("invalid_goldbach_agent_metadata")
            lean_review.submission_inputs(db, owner, package, source_version, kproof_version)
            lean_review.check_submission_quota(db, owner, serialize=False)
            receipt = claim_at_submission(owner, binding, row["desk"], row["task_id"], activity_id, package.get("kind","prove"))
            official = uuid.UUID(receipt["claim_id"])
            if receipt["state"] == "released":
                raise ValueError("goldbach_claim_released")
            fields = ("task_id", "statement_sha256", "module", "file", "imports")
            if any(receipt[field] != package[field] for field in fields):
                goldbach.release(owner, official, "abandoned")
                raise ValueError("goldbach_frozen_task_changed_refresh_before_resubmitting")

        result = lean_review.queue(owner, binding, official, source_version, kproof_version, request_id, agent,
                                   peak_memory_bytes)
        return {**result, "activity_id": str(activity_id), "claim_id": str(activity_id),
                "work_no": artifacts.work_label(row["work_no"]) if row["work_no"] else None,
                "official_claim_id": str(official), "desk": row["desk"], "task_id": row["task_id"]}


def stop(owner, activity_id, reason):
    if reason not in goldbach.RELEASE_REASONS:
        raise ValueError("invalid_goldbach_release_reason")
    with connection() as db:
        row = activity(db, owner, activity_id, lock=True)
        if row is None:
            return goldbach.release(owner, activity_id, reason)
        if row["ended_at"]:
            return view(row)
        if row["submitted"]:
            if row["direct_review_activity"]:
                verdict = db.execute("""SELECT lower(receipt->>'verdict') FROM goldbach_ci_receipts WHERE direct_id=%s
                    ORDER BY run_id DESC,run_attempt DESC LIMIT 1""",(row["direct_submission_id"],)).fetchone()
            else:
                verdict = db.execute("SELECT status->>'state' FROM goldbach_submissions WHERE claim_id=%s",
                                 (row["official_claim_id"],)).fetchone()
            if not verdict or verdict[0] not in {"rejected", "expired", "released", "error"}:
                raise ValueError("goldbach_submission_already_started")
        elif row["official_claim_id"] is not None and not row["released"]:
            goldbach.release(owner, row["official_claim_id"], reason, allow_prepared=True)
        db.execute("UPDATE ai4s_task_work SET ended_at=now(),updated_at=now() WHERE id=%s", (activity_id,))
        return view(activity(db, owner, activity_id))


def status(owner, activity_id):
    with connection() as db:
        row = activity(db, owner, activity_id)
    if row is None:
        return lean_review.status(owner, activity_id)
    result = view(row)
    if row["submitted"]:
        result.update(lean_review.status(owner, row["official_claim_id"] or activity_id))
        result["claim_id"] = str(activity_id)
    return result


def reset_submission(owner, activity_id):
    """Keep immutable votes and CI records on the old attempt; return one resumable successor."""
    with connection() as db:
        db.execute("SELECT id FROM participants WHERE id=%s FOR NO KEY UPDATE", (owner,))
        row = activity(db, owner, activity_id, lock=True)
        if not row or row["desk"] == BOARD_DESK or not row["work_no"]:
            raise ValueError("goldbach_proof_activity_required")
        successor = db.execute("SELECT id FROM ai4s_task_work WHERE supersedes=%s", (activity_id,)).fetchone()
        if successor:
            return view(activity(db, owner, successor[0]))
        # An active task of the same member may have been started since the failed one.
        if db.execute("""SELECT 1 FROM ai4s_task_work WHERE owner=%s AND desk=%s AND task_id=%s
                         AND ended_at IS NULL AND id<>%s""",(owner,row["desk"],row["task_id"],activity_id)).fetchone():
            raise ValueError("another_task_attempt_active")
        official = row["official_claim_id"]
        job = db.execute("""SELECT phase,reason FROM lean_review_jobs
            WHERE claim_id=%s OR activity_id=%s FOR UPDATE""", (official,activity_id)).fetchone()
        if not job:
            raise ValueError("no_failed_submission_to_reset")
        if row["direct_submission_id"]:
            latest = db.execute("""SELECT lower(receipt->>'verdict') FROM goldbach_ci_receipts WHERE direct_id=%s
                ORDER BY run_id DESC,run_attempt DESC LIMIT 1""",(row["direct_submission_id"],)).fetchone()
            state = latest[0] if latest else None
        elif official:
            official_status = goldbach.status(owner, official)
            if official_status.get("refresh_failed"):
                raise ValueError("goldbach_confirm_previous_attempt_before_reset")
            state = official_status["state"]
        else:
            state = None
        if state not in {"rejected","error","expired","released"}:
            if job[0] != "fallback_blocked" or state not in {None,"working","claimed"}:
                raise ValueError("only_failed_submissions_can_be_reset")
            if official:
                goldbach.release(owner,official,"abandoned",terminal_review=True)
        db.execute("UPDATE ai4s_task_work SET ended_at=coalesce(ended_at,now()) WHERE id=%s",(activity_id,))
        fresh = uuid.uuid4()
        db.execute("""INSERT INTO ai4s_task_work(id,owner,desk,task_id,statement_sha256,package,work_no,supersedes)
            VALUES (%s,%s,%s,%s,%s,%s,%s,%s)""",(fresh,owner,row["desk"],row["task_id"],row["statement_sha256"],
            Jsonb(row["package"]),row["work_no"],activity_id))
        return view(activity(db,owner,fresh))
