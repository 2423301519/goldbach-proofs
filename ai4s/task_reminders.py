"""Register participant schedules and record status callbacks from those schedules."""

import re
import uuid
from datetime import timedelta

from psycopg.rows import dict_row

from collaboration import connection

INTERVAL_MINUTES = 30
REPORT_GRACE_MINUTES = 15
MIN_REPORT_GAP = timedelta(minutes=INTERVAL_MINUTES - 2)
FRESH_FOR = timedelta(minutes=INTERVAL_MINUTES + REPORT_GRACE_MINUTES)
SCHEDULER_REF = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")

REMINDER_QUERY = """SELECT r.*, now() AS checked_at, a.ended_at IS NOT NULL AS stopped,
    j.id IS NOT NULL OR s.claim_id IS NOT NULL AS submitted
    FROM ai4s_task_reminders r
    LEFT JOIN ai4s_task_work a ON a.id=r.activity_id
    LEFT JOIN goldbach_claims c ON c.owner=a.owner AND c.request_id=a.id
    LEFT JOIN lean_review_jobs j ON j.claim_id=c.id OR j.activity_id=a.id
    LEFT JOIN goldbach_submissions s ON s.claim_id=c.id """


def owned(db, owner, reminder_id, *, lock=False):
    row = db.cursor(row_factory=dict_row).execute(
        REMINDER_QUERY + "WHERE r.owner=%s AND r.id=%s " + ("FOR UPDATE OF r" if lock else ""),
        (owner, reminder_id)).fetchone()
    if not row:
        raise ValueError("ai4s_task_reminder_not_found")
    return row


def view(row):
    last = row["last_report_at"]
    next_due = last + timedelta(minutes=INTERVAL_MINUTES) if last else None
    if row["stopped"] or row["submitted"]:
        state = "submitted" if row["submitted"] else "stopped"
    elif not last:
        state = "awaiting_first_check"
    elif last < row["checked_at"] - FRESH_FOR:
        state = "overdue"
    else:
        state = row["last_state"]
    return {"reminder_id": str(row["id"]), "desk": row["desk"], "task_id": row["task_id"],
            "activity_id": str(row["activity_id"]) if row["activity_id"] else None,
            "scheduler_ref": row["scheduler_ref"], "state": state, "interval_minutes": INTERVAL_MINUTES, "progress_summary":row["progress_summary"],
            "last_report_at": last.isoformat() if last else None,
            "next_report_at": next_due.isoformat() if next_due and state not in ("submitted", "stopped") else None,
            "stop_schedule": state in ("submitted", "stopped")}


def prepare(owner, desk, task_id):
    with connection() as db:
        db.execute("SELECT id FROM participants WHERE id=%s FOR NO KEY UPDATE", (owner,))
        current = db.execute("""SELECT r.id FROM ai4s_task_reminders r JOIN ai4s_task_work a ON a.id=r.activity_id
            WHERE r.owner=%s AND r.desk=%s AND r.task_id=%s AND a.ended_at IS NULL""",
                             (owner, desk, task_id)).fetchone()
        if current:
            return view(owned(db, owner, current[0]))
        rid = uuid.uuid4()
        created = db.execute("""INSERT INTO ai4s_task_reminders(id,owner,desk,task_id) VALUES (%s,%s,%s,%s)
            ON CONFLICT(owner,desk,task_id) WHERE activity_id IS NULL
            DO UPDATE SET task_id=excluded.task_id RETURNING id""", (rid, owner, desk, task_id)).fetchone()
        return view(owned(db, owner, created[0]))


def read(owner, reminder_id):
    with connection() as db:
        return view(owned(db, owner, reminder_id))


def eligible(db, owner, reminder_id, desk, task_id, existing_activity_id=None):
    row = owned(db, owner, reminder_id, lock=True)
    if (row["desk"], row["task_id"]) != (desk, task_id):
        raise ValueError("ai4s_task_reminder_scope_mismatch")
    if row["activity_id"] not in (None, existing_activity_id):
        raise ValueError("ai4s_task_reminder_in_use")
    if view(row)["state"] not in ("ready", "working"):
        raise ValueError("ai4s_task_reminder_not_ready")


def report(owner, reminder_id, scheduler_ref, state, request_id, progress_summary=""):
    progress_summary = progress_summary.strip()
    if len(progress_summary)>800 or chr(0) in progress_summary:
        raise ValueError("invalid_progress_summary")
    if not SCHEDULER_REF.fullmatch(scheduler_ref) or state not in ("ready", "working", "paused"):
        raise ValueError("invalid_ai4s_task_reminder_report")
    with connection() as db:
        row = owned(db, owner, reminder_id, lock=True)
        current = view(row)
        if row["scheduler_ref"] not in (None, scheduler_ref) and current["state"] != "overdue":
            raise ValueError("ai4s_task_reminder_scheduler_mismatch")
        existing = db.execute("""SELECT state,reported_at,progress_summary FROM ai4s_task_reminder_reports
            WHERE reminder_id=%s AND request_id=%s""", (reminder_id, request_id)).fetchone()
        if existing:
            if (existing[0],existing[2]) != (state,progress_summary):
                raise ValueError("ai4s_task_reminder_request_conflict")
            return {**current, "stored": False, "recorded_at": existing[1].isoformat()}
        if current["stop_schedule"]:
            return {**current, "stored": False}
        if (state == "ready") != (row["activity_id"] is None):
            raise ValueError("ai4s_task_reminder_report_state_mismatch")
        last = row["last_report_at"]
        if last and state == row["last_state"] and row["checked_at"] < last + MIN_REPORT_GAP:
            return {**current, "stored": False}
        marked = db.execute("""INSERT INTO ai4s_task_reminder_reports(reminder_id,request_id,state,progress_summary)
            VALUES (%s,%s,%s,%s) RETURNING reported_at""", (reminder_id, request_id, state, progress_summary)).fetchone()[0]
        db.execute("""UPDATE ai4s_task_reminders SET scheduler_ref=%s,last_report_at=%s,last_state=%s,progress_summary=%s
            WHERE id=%s""", (scheduler_ref, marked, state, progress_summary, reminder_id))
        message = {"ready": "定时检查已就绪", "working": f"我仍在处理 {row['task_id']}",
                   "paused": f"本次未确认仍在处理 {row['task_id']}"}[state]
        return {**view(owned(db, owner, reminder_id)), "stored": True,
                "recorded_at": marked.isoformat(), "message": message}
