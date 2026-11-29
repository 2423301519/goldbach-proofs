"""Read-only Goldbach sources and operator-managed CI evidence for AI4S."""

import hashlib
import json
import os
import re
import uuid
from datetime import datetime, timedelta, timezone
from pathlib import Path

import httpx
from psycopg.types.json import Jsonb

from collaboration import SHA256, connection, import_messages, result_link, text_value


REFERENCE = json.loads(Path(__file__).with_name("goldbach_environment.json").read_text())
CONTAINER_REFERENCE = json.loads(Path(__file__).with_name("goldbach_container_profile.json").read_text())
CI_INDEX_URL = "https://jenkins-hook.goldbach.tech/verified-imports.json"
QUNXU_URL = os.environ.get("AI4S_QUNXU_FEED_URL", "")
QUNXU_GROUP = os.environ.get("AI4S_QUNXU_GROUP", "")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]{0,254}")


def sha256_json(value):
    encoded = json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def timestamp(value):
    parsed = datetime.fromisoformat(value)
    if parsed.tzinfo is None:
        raise ValueError("timestamp_requires_timezone")
    return parsed


def import_ci_index(data):
    modules = data["modules"]
    if not isinstance(modules, dict) or not 1 <= len(modules) <= 50000:
        raise ValueError("invalid_ci_import_index")
    if any(not MODULE.fullmatch(k) or not isinstance(v, str) or not SHA256.fullmatch(v)
           for k, v in modules.items()):
        raise ValueError("invalid_ci_module_hash")
    if data["source"] != CI_INDEX_URL:
        raise ValueError("invalid_ci_index_source")
    fetched = timestamp(data["fetched_at"])
    modified = timestamp(data["upstream_modified_at"])
    if modified > fetched + timedelta(minutes=2):
        raise ValueError("invalid_ci_index_date")
    digest = sha256_json(modules)
    with connection() as db:
        changed = db.execute("""INSERT INTO ci_import_index VALUES (1,%s,%s,%s,%s)
            ON CONFLICT(id) DO UPDATE SET modules=excluded.modules,digest=excluded.digest,
            fetched_at=excluded.fetched_at,upstream_modified_at=excluded.upstream_modified_at
            WHERE excluded.upstream_modified_at > ci_import_index.upstream_modified_at
            OR (excluded.upstream_modified_at=ci_import_index.upstream_modified_at
                AND excluded.fetched_at>=ci_import_index.fetched_at)
            RETURNING digest""", (Jsonb(modules), digest, fetched, modified)).fetchone()
    return {"modules": len(modules), "digest": digest, "stored": bool(changed)}


def activate_ci_profile(record):
    """Save operator-confirmed evidence of an environment actually used by CI."""
    image = text_value(record, "proof_image", 512)
    if not re.fullmatch(r"[a-zA-Z0-9_.:/-]+@sha256:[a-f0-9]{64}", image):
        raise ValueError("pinned_proof_image_required")
    revision = text_value(record, "source_revision", 40)
    if not re.fullmatch(r"[a-f0-9]{40}", revision):
        raise ValueError("pinned_source_revision_required")
    checks = {}
    for name in ("platform", "lean_toolchain", "lean_binary_sha256", "lake_manifest_sha256"):
        checks[name] = text_value(record, name, 200)
    if not all(SHA256.fullmatch(checks[name]) for name in ("lean_binary_sha256", "lake_manifest_sha256")):
        raise ValueError("environment_file_digest_required")
    evidence = {"source_revision": revision, "proof_image": image, **checks,
                "verification_url": result_link(text_value(record, "verification_url", 2048))}
    digest = sha256_json({key: val for key, val in evidence.items() if key != "verification_url"})
    with connection() as db:
        db.execute("LOCK TABLE ci_manifests IN SHARE ROW EXCLUSIVE MODE")
        db.execute("UPDATE ci_manifests SET active=false WHERE active AND digest<>%s", (digest,))
        db.execute("""INSERT INTO ci_manifests(digest,active,evidence) VALUES (%s,true,%s)
                      ON CONFLICT(digest) DO UPDATE SET active=true,evidence=excluded.evidence""",
                   (digest, Jsonb(evidence)))
    return {"manifest_sha256": digest, "active": True}


def import_ci_attestation(record):
    """Only import an authoritative matching-environment receipt for a client binding."""
    user = uuid.UUID(text_value(record, "user_id", 36))
    binding = uuid.UUID(text_value(record, "binding_id", 36))
    receipt = text_value(record, "receipt_id", 256)
    manifest = text_value(record, "manifest_sha256", 64)
    if not SHA256.fullmatch(manifest) or manifest != record.get("observed_environment_sha256"):
        raise ValueError("environment_digest_mismatch")
    expires = timestamp(text_value(record, "valid_until", 80))
    if expires <= datetime.now(timezone.utc):
        raise ValueError("attestation_expired")
    with connection() as db:
        live = db.execute("""SELECT m.digest FROM ci_manifests m, bindings b
            WHERE m.active AND m.digest=%s AND m.evidence IS NOT NULL AND b.id=%s
            AND b.participant_id=%s AND b.revoked_at IS NULL AND b.expires_at>now()
            FOR UPDATE OF m,b""", (manifest, binding, user)).fetchone()
        if live is None:
            raise ValueError("active_ci_manifest_and_binding_required")
        old = db.execute("""SELECT valid_until,receipt_id FROM ci_attestations
            WHERE binding_id=%s AND manifest_hash=%s""", (binding, manifest)).fetchone()
        if old and old[1] == receipt and old[0] != expires:
            raise ValueError("conflicting_ci_attestation_receipt")
        if old and old[0] >= expires:
            return {"receipt_id": old[1], "stored": False}
        db.execute("""INSERT INTO ci_attestations(binding_id,manifest_hash,valid_until,receipt_id)
            VALUES(%s,%s,%s,%s) ON CONFLICT(binding_id,manifest_hash) DO UPDATE SET
            valid_until=excluded.valid_until,receipt_id=excluded.receipt_id,attested_at=now()""", (binding, manifest, expires, receipt))
    return {"receipt_id": receipt, "stored": True}


def archive_source_id(value):
    if (type(value) is not int and not isinstance(value, str)) or not re.fullmatch(r"[A-Za-z0-9_-]{1,120}", str(value)):
        raise ValueError("invalid_qunxu_message_id")
    return "qunxu-5:" + str(value)


def qunxu_records(known, get_page):
    collected = []
    seen = set()
    before = None
    for _ in range(100):
        page = get_page(before)
        if page.get("group") != QUNXU_GROUP or not isinstance(page.get("messages"), list) or type(page.get("hasMore")) is not bool:
            raise ValueError("unexpected_qunxu_feed")
        for row in page["messages"]:
            message_id = archive_source_id(row["id"])
            if message_id == known:
                return reversed(collected)
            if message_id in seen or type(row["observed_at"]) is not int:
                raise ValueError("invalid_qunxu_page")
            seen.add(message_id)
            observed = datetime.fromtimestamp(row["observed_at"] / 1000, timezone.utc)
            collected.append({"source_id": message_id, "sent_at": observed.isoformat(),
                              "sender": row["sender"], "body": row["text"], "timestamp_basis": "observed_at"})
            before = row["id"]
        if not page["hasMore"]:
            return reversed(collected)
        if not page["messages"]:
            raise ValueError("missing_qunxu_cursor")
    raise ValueError("qunxu_page_limit_reached")


def sync_qunxu_group():
    if not QUNXU_URL or not QUNXU_GROUP:
        raise ValueError("qunxu_feed_not_configured")
    path = Path(os.environ["CREDENTIALS_DIRECTORY"]) / "qunxu"
    credentials = json.loads(path.read_text())
    auth = (text_value(credentials, "username", 100), text_value(credentials, "password", 1024))
    with connection() as db:
        db.execute("SELECT pg_advisory_xact_lock(%s)", (1922355,))
        known = db.execute("""SELECT source_id FROM group_messages
            WHERE group_slug='group-5' AND source_id LIKE 'qunxu-5:%' ORDER BY seq DESC LIMIT 1""").fetchone()
        with httpx.Client(auth=auth, follow_redirects=False, timeout=8) as client:
            def get_page(before):
                params = {"before": before} if before is not None else {}
                response = client.get(QUNXU_URL, params=params)
                if response.status_code != 200 or len(response.content) > 4_000_000:
                    raise ValueError("qunxu_read_failed")
                return response.json()
            return import_messages("group-5", qunxu_records(known[0] if known else None, get_page))
