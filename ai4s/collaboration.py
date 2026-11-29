"""Persistence shared by MCP handlers and the internal operator command."""
import hashlib
import re
import secrets
import uuid
from datetime import datetime
from urllib.parse import urlsplit

import psycopg
from argon2 import PasswordHasher
from argon2.exceptions import VerifyMismatchError

passwords = PasswordHasher()
SHA256 = re.compile(r"[a-f0-9]{64}")


def connection():
    return psycopg.connect("dbname=mathmcp", connect_timeout=3)


def digest(value):
    return hashlib.sha256(value.encode()).digest()


def new_binding(db, uid, agent):
    token, binding = secrets.token_urlsafe(48), uuid.uuid4()
    db.execute("""INSERT INTO bindings(id,participant_id,agent,token_digest,expires_at)
                  VALUES (%s,%s,%s,%s,now()+interval '30 days')""",
               (binding, uid, agent, digest(token)))
    return {"user_id": str(uid), "binding_id": str(binding), "token": token}


def set_github_role(github_uid, role, reason):
    """Grant, change, or revoke an internal role from the operator backend."""
    if type(github_uid) is not int or not 0 < github_uid < 2**63:
        raise ValueError("invalid_github_user_id")
    if role not in ("participant", "maintainer", "admin"):
        raise ValueError("invalid_internal_role")
    reason = reason.strip()
    if not 1 <= len(reason) <= 1000 or chr(0) in reason:
        raise ValueError("invalid_role_change_reason")
    with connection() as db:
        link = db.execute("""SELECT handle FROM goldbach_links WHERE github_uid=%s FOR UPDATE""",
                          (github_uid,)).fetchone()
        if not link:
            raise ValueError("verified_github_identity_required")
        previous = db.execute("SELECT role FROM github_role_grants WHERE github_uid=%s",
                              (github_uid,)).fetchone()
        old_role = previous[0] if previous else "participant"
        if role != old_role:
            if role == "participant":
                db.execute("DELETE FROM github_role_grants WHERE github_uid=%s", (github_uid,))
                db.execute("DELETE FROM github_verified_bindings WHERE github_uid=%s", (github_uid,))
            else:
                db.execute("""INSERT INTO github_role_grants(github_uid,role) VALUES (%s,%s)
                    ON CONFLICT(github_uid) DO UPDATE SET role=excluded.role""", (github_uid, role))
            db.execute("""INSERT INTO github_role_changes(github_uid,previous_role,role,reason)
                VALUES (%s,%s,%s,%s)""", (github_uid, old_role, role, reason))
    return {"github_uid": github_uid, "handle": link[0], "role": role, "changed": role != old_role}


def text_value(row, key, maximum):
    value = row.get(key)
    if not isinstance(value, str) or not value.strip() or len(value) > maximum or "\x00" in value:
        raise ValueError("invalid_"+key)
    return value


def result_link(value):
    p = urlsplit(value)
    if len(value)>2048 or p.scheme!="https" or not p.hostname or p.username or p.password or p.query or p.fragment or any(c.isspace() or ord(c)<32 for c in value):
        raise ValueError("expected_stable_https_result_link")
    return value


def import_messages(group, records):
    inserted = unchanged = 0
    with connection() as db:
        # Serialize imports per group so a later committed cursor never skips an earlier insert.
        if not db.execute("SELECT 1 FROM chat_groups WHERE slug=%s FOR UPDATE", (group,)).fetchone():
            raise ValueError("unknown_group")
        for record in records:
            if not isinstance(record, dict) or record.get("group", group) != group:
                raise ValueError("wrong_group_or_record")
            key = text_value(record,"source_id",256)
            sent = datetime.fromisoformat(text_value(record,"sent_at",64))
            if sent.tzinfo is None:
                raise ValueError("sent_at_requires_timezone")
            sender, body = text_value(record,"sender",256), text_value(record,"body",32000)
            kind = record.get("kind","message")
            if kind not in ("message","summary"):
                raise ValueError("invalid_kind")
            basis = record.get("timestamp_basis", "sent_at")
            if basis not in ("sent_at", "observed_at"):
                raise ValueError("invalid_timestamp_basis")
            fields=(sent,sender,body,kind,basis)
            saved=db.execute("""INSERT INTO group_messages(group_slug,source_id,sent_at,sender,body,kind,timestamp_basis)
                VALUES (%s,%s,%s,%s,%s,%s,%s) ON CONFLICT(group_slug,source_id) DO NOTHING RETURNING seq""",
                (group,key,*fields)).fetchone()
            if saved:
                inserted+=1
            else:
                previous=db.execute("""SELECT sent_at,sender,body,kind,timestamp_basis FROM group_messages
                    WHERE group_slug=%s AND source_id=%s""",(group,key)).fetchone()
                if previous!=fields:
                    raise ValueError("conflicting_source_id")
                unchanged+=1
    return {"group":group,"inserted":inserted,"unchanged":unchanged}


def import_ci_result(record):
    """Accept a receipt normalized by a trusted operator from its authoritative CI source."""
    if not isinstance(record,dict): raise ValueError("invalid_receipt")
    run=text_value(record,"run_id",256)
    submission=uuid.UUID(text_value(record,"submission_id",36))
    producer=text_value(record,"producer_agent_id",256)
    agent=text_value(record,"agent_id",256)
    env=text_value(record,"environment_sha256",64)
    if not SHA256.fullmatch(env):raise ValueError("invalid_environment_sha256")
    kind,verdict=record.get("kind"),record.get("verdict")
    if kind not in ("generate","verify") or verdict not in ("passed","failed","execution_error"):
        raise ValueError("invalid_result")
    if kind=="verify" and agent==producer:raise ValueError("independent_agent_required")
    link=result_link(text_value(record,"result_url",2048))
    with connection() as db:
        target=db.execute("""SELECT p.statement_hash,s.proof_sha256 FROM proof_submissions s
            JOIN publications p ON p.id=s.publication_id WHERE s.id=%s FOR UPDATE OF s""",(submission,)).fetchone()
        if target!=(record.get("statement_sha256"),record.get("proof_sha256")):
            raise ValueError("submission_or_hash_mismatch")
        existing_producer=db.execute("SELECT producer_agent_id FROM ci_results WHERE submission_id=%s LIMIT 1",(submission,)).fetchone()
        if existing_producer and existing_producer[0]!=producer:raise ValueError("producer_mismatch")
        if kind=="generate" and agent!=producer:raise ValueError("producer_mismatch")
        args=(submission,kind,agent,producer,env,verdict,link)
        added=db.execute("""INSERT INTO ci_results(run_id,submission_id,kind,agent_id,producer_agent_id,
            environment_sha256,verdict,result_url) VALUES (%s,%s,%s,%s,%s,%s,%s,%s)
            ON CONFLICT(run_id) DO NOTHING RETURNING run_id""",(run,*args)).fetchone()
        if not added:
            old=db.execute("""SELECT submission_id,kind,agent_id,producer_agent_id,environment_sha256,
                verdict,result_url FROM ci_results WHERE run_id=%s""",(run,)).fetchone()
            if old!=args:raise ValueError("conflicting_ci_run")
    return {"run_id":run,"inserted":bool(added)}
