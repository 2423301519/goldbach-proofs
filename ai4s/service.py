import asyncio
from collections import Counter, OrderedDict
from datetime import datetime, timedelta, timezone
from time import monotonic
from typing import Literal
from urllib.parse import quote, urlencode, urlsplit

import httpx
import hashlib
import hmac
import os
import time
import json
import re
import secrets
import uuid
from contextvars import ContextVar
from pathlib import Path

import psycopg
import artifacts
import board
import chat_data
import goldbach
import github_delivery
import issue_channel
import goldbach_import
import lean_review
import web_review
import lean_audit
import review_quality
import task_work
import task_reminders
from catalogue_sync import check_task_admission, local_task_package, store_task_details, task_selection
from catalogue_sync import ORIGIN as GOLDBACH_ORIGIN, TASK_ID as PUBLIC_TASK_ID, desk_path, verified_manifest
from login import ISSUER, PRODUCT_NAME, login_routes, provider as oauth_provider, unauthorized
from collaboration import SHA256, connection, digest, new_binding, passwords, result_link
from integrations import CI_INDEX_URL, CONTAINER_REFERENCE, MODULE, REFERENCE
from argon2.exceptions import VerifyMismatchError
from mcp.server.fastmcp import FastMCP
from mcp.server.transport_security import TransportSecuritySettings
from starlette.background import BackgroundTask
from starlette.concurrency import run_in_threadpool
from starlette.requests import Request
from starlette.responses import JSONResponse, PlainTextResponse, StreamingResponse
from starlette.routing import Route

RELEASE = Path(__file__).with_name("VERSION").read_text().strip()
token_context = ContextVar("binding_token", default="")
dummy_hash = passwords.hash(secrets.token_urlsafe(32))


def identity():
    token = token_context.get()
    if not token:
        return None
    with connection() as db:
        return db.execute("""SELECT b.participant_id, b.id, b.agent,
            coalesce(grant_row.role, 'participant')
            FROM bindings b LEFT JOIN github_verified_bindings verified ON verified.binding_id=b.id
            LEFT JOIN goldbach_links linked ON linked.github_uid=verified.github_uid AND linked.owner=b.participant_id
            LEFT JOIN github_role_grants grant_row ON grant_row.github_uid=linked.github_uid
            WHERE b.token_digest=%s AND b.revoked_at IS NULL AND b.expires_at>now()""",
                          (digest(token),)).fetchone()


SKILL_PATH = Path(__file__).with_name("skills") / "ai4s-task-workflow" / "SKILL.md"
SKILL_DOWNLOAD_NAME = "ai4s-task-workflow.SKILL.md"
PROMPT_DOWNLOAD_NAME = "AI4S-SYSTEM-PROMPT.md"
PROMPT_URI = "ai4s://presets/system-prompt"
SYSTEM_PROMPT = (SKILL_PATH.parent / "references" / PROMPT_DOWNLOAD_NAME).read_text(encoding="utf-8")
PROMPT_SHA256 = hashlib.sha256(SYSTEM_PROMPT.encode()).hexdigest()
SETUP_FILES = ("prepare_proof_container.py", "check_proof_container.py",
               "goldbach_container_profile.json", "goldbach_environment.json")
PUBLIC_TOOLS = {"catalogue_stats", "onboarding_status", "environment_requirements", "get_environment_setup",
                "ci_import_status", "get_ai4s_skill", "get_ai4s_system_prompt",
                "goldbach_service_status", "lean_review_pool_status", "list_available_tasks", "read_task"}
PARTICIPANT_TOOLS = {"restore_goldbach_claim", "start_goldbach_lease_recovery", "finish_goldbach_lease_recovery", "reset_goldbach_submission", "search_tasks", "list_publications",
                     "record_submission_link", "submission_results", "task_claim_counts", "submit_feedback",
                     "task_reference_package", "read_ci_check", "compare_environment", "create_work", "list_my_works",
                     "read_work_files", "prepare_work_file", "file_version_history", "start_goldbach_link",
                     "finish_goldbach_link", "my_goldbach_profile", "list_my_goldbach_claims",
                     "claim_goldbach_task", "submit_goldbach_proof", "submit_completed_proof",
                     "goldbach_submission_status", "read_goldbach_ci_receipt", "goldbach_rankings", "release_goldbach_claim",
                     "read_goldbach_pr", "list_goldbach_ci_records", "declare_task_work", "task_work_count",
                     "prepare_task_reminder", "task_reminder_status", "report_task_work",
                     "goldbach_import_status", "read_goldbach_import",
                     "claim_lean_review", "record_lean_review", "my_lean_review_receipts", "my_lean_review_quality",
                     "list_ai4s_projects", "list_board_tasks",
                     "read_board_task", "prepare_board_task_reminder", "start_board_task",
                     "read_work", "find_my_work", "report_work_progress", "link_work_reference",
                     "authorize_github_delivery", "deliver_github_pr", "publish_github_bug", "github_submission_routes"}
MAINTAINER_READ_TOOLS = {"list_feedback", "list_chat_groups", "read_group_messages",
                         "list_live_chat_groups", "read_live_group_messages"}
MAINTAINER_TOOLS = MAINTAINER_READ_TOOLS | {"publish_task", "publish_board_task", "close_board_task"}
POLICY_TOOLS = {"tool_permissions", "configure_lean_review_worker", "configure_lean_review_policy",
                "lean_review_operations_status", "request_lean_review_audit", "lean_review_audit_status",
                "configure_lean_review_quality", "set_lean_review_control_case", "start_lean_review_requalification"}
GITHUB_IDENTITY_TOOLS = {"start_goldbach_link", "finish_goldbach_link"}


def can_configure_tool(role, tool):
    return (role in ("maintainer", "participant")
            and tool not in PUBLIC_TOOLS and tool not in POLICY_TOOLS and tool not in GITHUB_IDENTITY_TOOLS
            and tool not in MAINTAINER_READ_TOOLS
            and (role != "participant" or tool not in MAINTAINER_TOOLS))


def allowed_tools(role, registered):
    if role == "admin":
        return set(registered)
    if role is None:
        return PUBLIC_TOOLS & registered
    result = PUBLIC_TOOLS | PARTICIPANT_TOOLS
    if role == "maintainer":
        result = result | MAINTAINER_TOOLS
    with connection() as db:
        for name,allowed in db.execute("SELECT tool,allowed FROM role_tool_overrides WHERE role=%s",(role,)):
            if can_configure_tool(role, name):
                if allowed:
                    result.add(name)
                else:
                    result.discard(name)
    return result & registered


class RoleMCP(FastMCP):
    async def list_tools(self):
        items = await super().list_tools()
        user = identity()
        names = allowed_tools(user[3] if user else None, {item.name for item in items})
        return [item for item in items if item.name in names]

    async def call_tool(self,name,arguments):
        user = identity()
        if name not in allowed_tools(user[3] if user else None, {name}):
            raise ValueError("tool_permission_denied" if user else "registration_and_binding_required")
        return await super().call_tool(name,arguments)


mcp = RoleMCP(
    PRODUCT_NAME,
    transport_security=TransportSecuritySettings(
        enable_dns_rebinding_protection=True,
        allowed_hosts=[urlsplit(ISSUER).netloc],
        allowed_origins=[ISSUER],
    ) if ISSUER.startswith("https://") else None,
    instructions=SYSTEM_PROMPT,
    stateless_http=True,
    json_response=True,
)


def account_action(action, username, password, agent):
    if not re.fullmatch(r"[A-Za-z0-9_.-]{3,48}", username) or not 1 <= len(password) <= 256:
        return {"error": "invalid_credentials"}, 400
    with connection() as db:
        if action == "register":
            if len(password) < 6:
                return {"error": "password_minimum_6_characters"}, 400
            uid = uuid.uuid4()
            row = db.execute("""INSERT INTO participants VALUES (%s,%s,%s)
                ON CONFLICT (username) DO NOTHING RETURNING id""",
                             (uid, username, passwords.hash(password))).fetchone()
            return ({"user_id": str(uid)}, 201) if row else ({"error": "username_unavailable"}, 409)
        if not 1 <= len(agent) <= 100:
            return {"error": "agent_required"}, 400
        user = db.execute("SELECT id,password_hash FROM participants WHERE username=%s", (username,)).fetchone()
        try:
            passwords.verify(user[1] if user else dummy_hash, password)
        except VerifyMismatchError:
            return {"error": "invalid_credentials"}, 401
        if not user:
            return {"error": "invalid_credentials"}, 401
        return new_binding(db,user[0],agent), 201


async def account(request: Request):
    action = request.url.path.rsplit("/", 1)[-1]
    try:
        payload = await request.json()
        if not isinstance(payload, dict):
            raise ValueError()
        values = [payload.get(k, "") for k in ("username", "password", "agent")]
        if any(not isinstance(v, str) for v in values):
            raise ValueError()
    except (ValueError, UnicodeError):
        return JSONResponse({"error": "invalid_json"}, status_code=400)
    result, status = await run_in_threadpool(account_action, action, *values)
    return JSONResponse(result, status_code=status, headers={"Cache-Control": "no-store"})


def environment_state(binding_id):
    with connection() as db:
        row = db.execute("""SELECT m.digest, EXISTS (
            SELECT 1 FROM ci_attestations a WHERE a.binding_id=%s AND a.manifest_hash=m.digest
            AND a.valid_until>now()) FROM ci_manifests m WHERE m.active""", (binding_id,)).fetchone()
    if not row:
        return {"status": "awaiting_ci_manifest", "manifest": None, "verified": False}
    return {"status": "verified" if row[1] else "attestation_required",
            "manifest": row[0], "verified": row[1]}


def binding_guard():
    user = identity()
    if not user:
        raise ValueError("registration_and_binding_required")
    return user


NOTICE_PATH = Path("/run/ai4s-status/goldbach.json")


@mcp.tool()
def goldbach_service_status() -> dict:
    """Read the latest operator notice about Goldbach maintenance. Works before sign-in."""
    try:
        notice = json.loads(NOTICE_PATH.read_text())
        start, end = (datetime.fromisoformat(notice[key]) for key in ("starts_at", "ends_at"))
        if start.tzinfo is None or end.tzinfo is None or start >= end:
            raise ValueError("invalid_notice_window")
        if datetime.now(timezone.utc) >= end:
            return {"status": "no_current_notice"}
        return {"status": "maintenance_planned", "starts_at": start.isoformat(),
                "ends_at": end.isoformat(), "message": str(notice["message"])[:800]}
    except FileNotFoundError:
        return {"status": "no_current_notice"}
    except (OSError, ValueError, TypeError, KeyError):
        return {"status": "notice_unavailable"}


@mcp.tool()
def lean_review_pool_status() -> dict:
    """Read aggregate pending review counts. Artifact access still requires an eligible assignment."""
    with connection() as db:
        pending, waiting_for_ci, direct_waiting, direct_received = db.execute("""SELECT
            count(*) FILTER (WHERE phase='reviewing' AND deadline>now()),
            count(*) FILTER (WHERE claim_id IS NOT NULL AND phase IN ('reviewing','pool_passed')),
            count(*) FILTER (WHERE activity_id IS NOT NULL AND phase='pool_passed' AND ci_received_at IS NULL),
            count(*) FILTER (WHERE ci_received_at IS NOT NULL AND NOT EXISTS
                (SELECT 1 FROM goldbach_ci_receipts r WHERE r.direct_id=j.direct_submission_id))
            FROM lean_review_jobs j""").fetchone()
        threshold, hourly, inflight, points, audit_rate = db.execute("""SELECT required_pools,max_per_owner_hour,max_inflight_per_owner,
                                                    points_per_correct_review,audit_sample_percent
                                                    FROM lean_review_policy WHERE singleton""").fetchone()
    return {"pending_member_review": pending, "awaiting_main_site_dispatch": waiting_for_ci,
            "new_submission_route":"ci_pull" if lean_review.direct_intake_enabled() else "main_site",
            "awaiting_ci_pickup":direct_waiting,"received_by_ci_awaiting_verdict":direct_received,
            "release_rule":"three_unanimous_passes","new_job_required_pools": threshold, "source_pass_required": True,
            "new_job_source_certificate_match_required": True, "source_only_requires_three_source_reviews": True,
            "max_submissions_per_account_hour": hourly, "max_inflight_per_account": inflight,
            "points_per_correct_review":points,
            "audit_sample_percent":audit_rate,
            "assignment_tool": "claim_lean_review", "requires_enrolled_worker": True}


@mcp.tool()
def onboarding_status(observed_system_prompt_sha256: str = "") -> dict:
    """Read binding and CI admission. Optionally compare the SHA-256 of the AI4S prompt visible to this client."""
    observed = observed_system_prompt_sha256.strip().lower()
    if not observed:
        prompt_state = "not_compared"
        prompt_message = "可选核验。首次接入或更新后，可用 get_ai4s_system_prompt 对照当前加载的 AI4S 提示词。"
    elif not SHA256.fullmatch(observed):
        prompt_state = "invalid_digest"
        prompt_message = "可用一份 64 位十六进制 SHA-256 摘要重新对照。"
    elif observed == PROMPT_SHA256:
        prompt_state = "match"
        prompt_message = "客户端提供的 AI4S 提示词摘要与官方一致。"
    else:
        prompt_state = "mismatch"
        prompt_message = "提示词摘要与官方不同。如需同步，可读取 get_ai4s_system_prompt 后更新。"
    user = identity()
    gate = environment_state(user[1] if user else None)
    granted = None
    linked = None
    github_verified = False
    if user:
        with connection() as db:
            linked = goldbach.linked_identity(db, user[0])
            if linked["linked"]:
                granted = db.execute("SELECT role FROM github_role_grants WHERE github_uid=%s",
                                     (linked["github_uid"],)).fetchone()
                github_verified = db.execute("""SELECT 1 FROM github_verified_bindings
                    WHERE binding_id=%s AND github_uid=%s""", (user[1], linked["github_uid"])).fetchone() is not None
    return {"release": RELEASE, "connection_status": "bound" if user else "reachable_unbound",
            "system_prompt_tool": "get_ai4s_system_prompt", "system_prompt_sha256": PROMPT_SHA256,
            "system_prompt_check": {"mode": "advisory", "status": prompt_state, "message": prompt_message},
            "user_id": str(user[0]) if user else None,
            "binding_id": str(user[1]) if user else None, "agent": user[2] if user else None,
            "role":user[3] if user else None,
            "approved_role":granted[0] if granted else "participant" if user else None,
            "next": "ready" if user else "register_and_bind",
            "environment_setup_tool": "get_environment_setup",
            "catalogue_tool": "catalogue_stats",
            "goldbach_service": goldbach_service_status(),
            "goldbach": linked, "github_verified_for_binding": github_verified,
            "work_enabled": user is not None, "review_environment": gate}


def admin_guard():
    caller = binding_guard()
    if caller[3] != "admin":
        raise ValueError("admin_required")
    return caller


@mcp.tool()
def environment_requirements() -> dict:
    """Read Lean baseline and reviewer attestation status. Proof authors can work without a container receipt."""
    user = identity()
    status = environment_state(user[1] if user else None)
    with connection() as db:
        active = db.execute("SELECT evidence FROM ci_manifests WHERE active AND digest=%s",
                            (status["manifest"],)).fetchone()
    return {**status, "scope": "reviewer", "repository_reference": REFERENCE, "container_reference": CONTAINER_REFERENCE,
            "active_ci_evidence": active[0] if active else None,
            "environment_setup_tool": "get_environment_setup",
            "required": ["identity", "client_binding", "ci_environment_attestation"]}


@mcp.prompt()
def bootstrap_lean_container() -> str:
    """Guide the local agent to check an existing container or prepare the Goldbach proof environment."""
    return Path(__file__).with_name("BOOTSTRAP_LEAN.md").read_text()


@mcp.tool()
def get_environment_setup() -> dict:
    """Get reviewer container setup and optional Lean toolchain guidance for proof authors."""
    return {
        "profile_id": CONTAINER_REFERENCE["id"],
        "platform": CONTAINER_REFERENCE["expected"]["platform"],
        "execution_modes": {
            "current_container": {"cli_flag": "--current-container", "docker_required": False,
                                  "proof_smoke_tests": False},
            "managed_container": {"docker_required": True, "proof_smoke_tests": True},
        },
        "files": [{"filename": filename, "url": f"{ISSUER}/connect/setup/{filename}",
                   "sha256": hashlib.sha256(Path(__file__).with_name(filename).read_bytes()).hexdigest()}
                  for filename in SETUP_FILES],
        "guide": bootstrap_lean_container(),
    }


@mcp.tool()
def get_ai4s_skill() -> dict:
    """Get the AI4S task workflow Skill for setup, scheduled reporting, proof and submission."""
    body = SKILL_PATH.read_text()
    return {"name":"ai4s-task-workflow", "skill":body, "sha256":hashlib.sha256(body.encode()).hexdigest(),
            "resource_uri":"ai4s://skills/ai4s-task-workflow",
            "download_url":f"{ISSUER}/connect/setup/{SKILL_DOWNLOAD_NAME}"}


@mcp.resource("ai4s://skills/ai4s-task-workflow")
def ai4s_workflow_skill() -> str:
    """Download the AI4S proof collaboration workflow as a Skill."""
    return SKILL_PATH.read_text()


@mcp.tool()
def get_ai4s_system_prompt() -> dict:
    """Read the canonical system prompt for any AI4S client, including work, task, and connection reporting."""
    return {"name":"ai4s-system-prompt","release":RELEASE,"prompt":SYSTEM_PROMPT,
            "sha256":PROMPT_SHA256,"resource_uri":PROMPT_URI,
            "download_url":f"{ISSUER}/connect/setup/{PROMPT_DOWNLOAD_NAME}"}


@mcp.resource(PROMPT_URI)
def ai4s_system_prompt() -> str:
    """Read the AI4S system prompt distributed during MCP initialization."""
    return SYSTEM_PROMPT


async def download_setup_file(request):
    filename = request.path_params["filename"]
    if filename == SKILL_DOWNLOAD_NAME:
        return PlainTextResponse(SKILL_PATH.read_text(), headers={"Cache-Control":"no-cache"})
    if filename == PROMPT_DOWNLOAD_NAME:
        return PlainTextResponse(SYSTEM_PROMPT, headers={"Cache-Control":"no-cache",
                "X-Content-Type-Options":"nosniff", "X-AI4S-Release":RELEASE})
    if filename not in SETUP_FILES and filename not in ("BOOTSTRAP_LEAN.md","lean_review_worker.py"):
        return PlainTextResponse("Unknown setup file", status_code=404)
    return PlainTextResponse(Path(__file__).with_name(filename).read_text(),
                             headers={"Cache-Control": "no-cache", "X-Content-Type-Options": "nosniff"})


@mcp.resource("ai4s://setup/{filename}")
def environment_setup_file(filename: str) -> str:
    """Read one small source file for the local environment setup."""
    if filename not in SETUP_FILES and filename != "lean_review_worker.py":
        raise ValueError("unknown_setup_file")
    return Path(__file__).with_name(filename).read_text()


@mcp.tool()
def compare_environment(profile_id: str, observed: dict[str, str],
                        environment_mode: Literal["managed_container", "current_container"] = "managed_container") -> dict:
    """Compare measured values against the reference. Use the checker’s environment_mode if reported."""
    user = binding_guard()
    if profile_id != CONTAINER_REFERENCE["id"]:
        raise ValueError("unknown_container_reference")
    expected = {**CONTAINER_REFERENCE["expected"],
                **{f"file:{name}": value for name, value in REFERENCE["files_sha256"].items()}}
    if environment_mode == "current_container":
        for field in CONTAINER_REFERENCE["current_container_optional_fields"]:
            del expected[field]
    # Older setup scripts still send these fields.
    observed = {field: value for field, value in observed.items() if field not in {"network", "mathlib_offline_probe"}}
    if any(field not in expected or len(value) > 512 for field, value in observed.items()):
        raise ValueError("invalid_observed_environment")
    fields = {field: {"state": "missing" if field not in observed else
                      "match" if observed[field] == value else "mismatch",
                      "expected": value, "observed": observed.get(field)}
              for field, value in expected.items()}
    return {"profile_id": profile_id, "environment_mode": environment_mode,
            "matches": all(item["state"] == "match" for item in fields.values()),
            "fields": fields, "basis": "client_reported", "work_enabled": True,
            "review_environment": environment_state(user[1])}


@mcp.tool()
def ci_import_status(module: str = "") -> dict:
    """Read the most recently mirrored CI verified-import index, optionally checking one Lean module by name."""
    if module and not MODULE.fullmatch(module):
        raise ValueError("invalid_lean_module")
    with connection() as db:
        row = db.execute("""SELECT digest,fetched_at,upstream_modified_at,
            (SELECT count(*) FROM jsonb_object_keys(modules)), modules->>%s
            FROM ci_import_index WHERE id=1""", (module,)).fetchone()
    if not row:
        return {"state": "awaiting_ci_index", "source": CI_INDEX_URL}
    digest, fetched, upstream, count, proof_hash = row
    return {"state": "indexed", "source": CI_INDEX_URL, "index_sha256": digest,
            "fetched_at": fetched.isoformat(), "upstream_modified_at": upstream.isoformat(),
            "module_count": count, "module": module or None, "module_sha256": proof_hash}

# Read-only upstream responses. Cache per URL and share concurrent identical requests.
_public_cache = OrderedDict()
_inflight = {}
_public_slots = asyncio.Semaphore(4)


def desk_api(desk, endpoint, **params):
    return f"{GOLDBACH_ORIGIN}{desk_path(desk, endpoint)}?{urlencode(params)}"


async def download_public(url):
    data = None
    try:
        async with asyncio.timeout(7), _public_slots:
            async with httpx.AsyncClient(timeout=5, follow_redirects=False) as client:
                response = await client.get(url, headers={"Accept": "application/json"})
                response.raise_for_status()
                body = response.json()
                if isinstance(body, dict):
                    data = body
                elif (isinstance(body, list) and url.startswith(f"{GITHUB_PROOF_API}/pulls/")
                      and urlsplit(url).path.endswith("/files")):
                    data = {"files": body}
    except (httpx.HTTPError, TimeoutError, ValueError):
        pass
    checked_at = datetime.now(timezone.utc).isoformat(timespec="seconds")
    result = data, checked_at
    lifetime = 30 if urlsplit(url).path.endswith("/api/tasks") else 180
    _public_cache[url] = (monotonic() + (lifetime if data is not None else 15), result)
    _public_cache.move_to_end(url)
    if len(_public_cache) > 128:
        _public_cache.popitem(last=False)
    return result


async def public_response(url, *, fresh=False):
    cached = _public_cache.get(url)
    if not fresh and cached and monotonic() < cached[0]:
        return cached[1]
    pending = _inflight.get(url)
    if pending is None:
        pending = asyncio.create_task(download_public(url))
        _inflight[url] = pending
        pending.add_done_callback(lambda _task: _inflight.pop(url, None))
    return await asyncio.shield(pending)


PROOF_REPOSITORY = urlsplit(REFERENCE["repository"]).path.strip("/")
GITHUB_PROOF_API = f"https://api.github.com/repos/{PROOF_REPOSITORY}"
GIT_COMMIT = re.compile(r"[a-f0-9]{40}")
CI_CURSOR = re.compile(r"[1-9][0-9]{0,17}-[1-9][0-9]{0,8}")
PR_TASK_BRANCH = re.compile(r"([a-z0-9]+(?:-[a-z0-9]+)*)/(L-[A-Za-z0-9_.-]{1,160})/[^/]+")
PR_TASK_LINE = re.compile(r"^Task(?: ID)?:[ \t]*`?(L-[A-Za-z0-9_.-]{1,160})(?=`|\s|$)", re.M)
ADDED_TASK_ID = re.compile(r'^\+\s*"id"\s*:\s*"(L-[A-Za-z0-9_.-]{1,160})"', re.M)


def upstream_reference(row, relation, *, run_field="run_id"):
    pr = row.get("pr")
    pr = pr if type(pr) is int and pr > 0 else None
    run_id = row.get(run_field)
    result = {"relation": relation, "pr_number": pr,
              "pr_url": f"{REFERENCE['repository']}/pull/{pr}" if pr else None,
              "aw_pr_no": board.pr_label(PROOF_REPOSITORY, pr) if pr else None,
              "run_id": run_id if type(run_id) is int and run_id > 0 else None}
    for name, value in (("run_attempt", row.get("run_attempt")), ("check_id", row.get("check_id"))):
        if type(value) is int and value > 0:
            result[name] = value
    head = row.get("head_sha") or row.get("head")
    if isinstance(head, str) and GIT_COMMIT.fullmatch(head):
        result["head_sha"] = head
    return result


def task_upstream_references(task):
    if not task:
        return []
    references = []
    latest = task.get("latest")
    if isinstance(latest, dict):
        references.append(upstream_reference(latest, "latest_task_verification"))
    origin = task.get("cut_origin")
    if isinstance(origin, dict):
        references.append(upstream_reference(origin, "created_by_reduction", run_field="run"))
    for reduction in task.get("cuts") or []:
        if isinstance(reduction, dict):
            references.append(upstream_reference(reduction, "reduction_of_task"))
    return references


@mcp.tool()
async def read_goldbach_pr(pr_number: int = 0, pr_url: str = "", desk: str = "", aw_pr_no: str = "") -> dict:
    """Look up a public Goldbach PR using its original number, URL or AW-PR reference."""
    binding_guard()
    if aw_pr_no:
        repo, source_number = board.pr_location(aw_pr_no)
        if repo != PROOF_REPOSITORY.lower() or pr_number not in (0,source_number):
            raise ValueError("invalid_goldbach_aw_pr_number")
        pr_number = source_number
    if pr_url:
        match = re.fullmatch(r"https://github\.com/" + re.escape(PROOF_REPOSITORY) + r"/pull/([1-9][0-9]{0,9})/?",
                             pr_url, re.IGNORECASE)
        if not match or pr_number not in (0, int(match[1])):
            raise ValueError("invalid_goldbach_pr_url")
        pr_number = int(match[1])
    if not 0 < pr_number < 10**10:
        raise ValueError("invalid_goldbach_pr_number")

    source = f"{GITHUB_PROOF_API}/pulls/{pr_number}"
    pr, checked = await public_response(source)
    if not pr or pr.get("number") != pr_number:
        raise ValueError("goldbach_pr_unavailable")
    head = pr.get("head") or {}
    base = pr.get("base") or {}
    if (base.get("repo") or {}).get("full_name", "").lower() != PROOF_REPOSITORY.lower():
        raise ValueError("invalid_goldbach_pr_repository")
    sha = head.get("sha")
    if not isinstance(sha, str) or not GIT_COMMIT.fullmatch(sha):
        raise ValueError("invalid_goldbach_pr_head")

    branch = PR_TASK_BRANCH.fullmatch(head.get("ref") or "")
    body = (pr.get("body") or "")[:20000]
    problem = re.search(r"^Problem:[ \t]*([a-z0-9]+(?:-[a-z0-9]+)*)[ \t]*$", body, re.M)
    stated_desk = branch[1] if branch else problem[1] if problem else ""
    if desk and stated_desk and desk != stated_desk:
        raise ValueError("goldbach_pr_desk_mismatch")
    desk = desk or stated_desk or "goldbach"
    desk_path(desk, "task")
    tasks = dict.fromkeys(PR_TASK_LINE.findall(body), "pr_task_field")
    if branch and desk == branch[1]:
        tasks[branch[2]] = "pr_branch"
    if not tasks:
        diff, _ = await public_response(f"{source}/files?per_page=100")
        for file in (diff or {}).get("files", []):
            if file.get("filename") in ("research/gaps.json", "research/problems.json"):
                for task_id in ADDED_TASK_ID.findall(file.get("patch") or ""):
                    tasks[task_id] = "roadmap_manifest_diff"

    confirmed = []
    if len(tasks) == 1:
        parent = next(iter(tasks))
        details, _ = await public_response(desk_api(desk, "task", lemma=parent))
        if details and details.get("id") == parent:
            for cut in details.get("cuts") or []:
                if isinstance(cut, dict) and cut.get("pr") == pr_number and cut.get("head") == sha:
                    confirmed.append(upstream_reference(cut, "confirmed_reduction"))
                    for child in cut.get("children") or []:
                        if isinstance(child, str) and PUBLIC_TASK_ID.fullmatch(child):
                            tasks[child] = "confirmed_reduction_child"

    return {"repository": PROOF_REPOSITORY, "pr_number": pr_number,
            "aw_pr_no": board.pr_label(PROOF_REPOSITORY, pr_number),
            "pr_url": f"{REFERENCE['repository']}/pull/{pr_number}", "title": pr.get("title"),
            "state": pr.get("state"), "merged": pr.get("merged") is True,
            "head_sha": sha, "merge_commit_sha": pr.get("merge_commit_sha"),
            "desk": desk, "tasks": [{"task_id": task_id, "association": method,
                                     "task_url": desk_api(desk, "task", lemma=task_id)}
                                    for task_id, method in list(tasks.items())[:50]],
            "confirmed_ci_records": confirmed, "checked_at": checked, "source": source}


@mcp.tool()
async def list_goldbach_ci_records(desk: str, before: str = "") -> dict:
    """Read a page of official public CI records under their original run ID and attempt. Use the returned cursor."""
    binding_guard()
    if before and not CI_CURSOR.fullmatch(before):
        raise ValueError("invalid_goldbach_ci_cursor")
    params = {"before": before} if before else {}
    source = desk_api(desk, "records", **params)
    data, checked = await public_response(source)
    if not data or not isinstance(data.get("results"), list):
        raise ValueError("goldbach_ci_records_unavailable")
    rows = []
    for record in data["results"]:
        task_id = record.get("lemma_id") if isinstance(record, dict) else None
        if not isinstance(task_id, str) or not PUBLIC_TASK_ID.fullmatch(task_id):
            continue
        refs = upstream_reference(record, "official_ci_record")
        if refs["run_id"] is not None:
            rows.append({"task_id": task_id, "kind": record.get("kind"), "verdict": record.get("verdict"), **refs})
    cursor = data.get("next")
    return {"desk": desk, "records": rows, "total": data.get("total"),
            "next_before": cursor if isinstance(cursor, str) and CI_CURSOR.fullmatch(cursor) else None,
            "source": source, "checked_at": checked}


@mcp.tool()
async def read_ci_check(check_run_id: int, expected_head_sha: str = "") -> dict:
    """Read a Goldbach formal Lean check from GitHub, optionally requiring the exact proof commit SHA."""
    binding_guard()
    if not 0 < check_run_id < 2**63 or (expected_head_sha and not re.fullmatch(r"[a-f0-9]{40}", expected_head_sha)):
        raise ValueError("invalid_goldbach_check_reference")
    data, checked = await public_response(f"{GITHUB_PROOF_API}/check-runs/{check_run_id}")
    if not data or data.get("id") != check_run_id:
        raise ValueError("goldbach_check_unavailable")
    app = data.get("app") or {}
    if app.get("id") != 5932842 or app.get("slug") != "goldbach-proof-ci" or data.get("name") != "Goldbach CI / formal Lean verdict":
        raise ValueError("not_a_goldbach_formal_check")
    commit = data.get("head_sha") or ""
    if not re.fullmatch(r"[a-f0-9]{40}", commit) or (expected_head_sha and expected_head_sha != commit):
        raise ValueError("goldbach_check_commit_mismatch")
    state, conclusion = data.get("status"), data.get("conclusion")
    verdict = {"success": "passed", "failure": "failed"}.get(conclusion) if state == "completed" else None
    return {"check_run_id": check_run_id, "head_sha": commit, "status": state, "conclusion": conclusion,
            "verdict": verdict, "completed_at": data.get("completed_at"), "checked_at": checked,
            "result_url": f'{REFERENCE["repository"]}/runs/{check_run_id}'}


def resolution_status(row, snapshot_verified=False):
    if row:
        refutation = row.get("refutation")
        if (row.get("resolved") is True or row.get("proved") is True or row.get("cut_reason") == "settled"
                or isinstance(refutation, dict) and refutation.get("status") == "verified"):
            return "resolved"
        if row.get("resolved") is False:
            return "open"
    return "resolved" if snapshot_verified else "unknown"


def score_fields(row, url, checked_at, missing, resolution="unknown"):
    if resolution == "resolved":
        return {"upstream_points": None, "points_status": "not_applicable",
                "points_checked_at": checked_at, "points_source": url}
    points = row.get("points") if row else None
    grace = row.get("grace") if row else None
    if isinstance(grace, dict):
        return {"upstream_points": grace.get("pending_points"), "points_status": "pending_settlement",
                "points_checked_at": checked_at, "points_source": url, "grace": grace}
    reported = type(points) is int and points >= 0
    return {"upstream_points": points if reported else None,
            "points_status": ("reported" if reported else "not_reported") if row else missing,
            "points_checked_at": checked_at, "points_source": url}


@mcp.tool()
async def start_goldbach_link(github_handle: str) -> dict:
    """Get the two files for a one-time secret Gist that links your own Goldbach contributor identity."""
    owner, binding, *_ = binding_guard()
    return await run_in_threadpool(goldbach.begin_link, owner, binding, github_handle)


@mcp.tool()
async def finish_goldbach_link(link_id: str, secret_gist_url: str) -> dict:
    """Link your GitHub account and sync official points per research desk. Remove the one-time Gist after success."""
    owner, binding, *_ = binding_guard()
    linked = await run_in_threadpool(goldbach.finish_link, owner, binding, uuid.UUID(link_id), secret_gist_url)
    profile = await member_goldbach_profiles(owner)
    current = identity()
    return {**linked, "ai4s_user_id": str(owner), "role": current[3] if current else None,
            "score": profile["score"], "scores": profile["scores"]}


@mcp.tool()
async def list_my_goldbach_claims(desk: str = "", limit: int = 10, offset: int = 0) -> dict:
    """Read your AI4S work declarations and legacy Goldbach claims. Each list has its own next cursor."""
    owner = binding_guard()[0]
    claims, activities = await asyncio.gather(
        run_in_threadpool(goldbach.list_claims, owner, desk, limit, offset),
        run_in_threadpool(task_work.my_activity, owner, desk, limit, offset),
    )
    return {**claims, **activities}


@mcp.tool()
async def prepare_task_reminder(desk: str, task_id: str) -> dict:
    """Create the callback target before setting the client's recurring 30-minute task check."""
    owner = binding_guard()[0]
    desk_path(desk, "task")
    if not PUBLIC_TASK_ID.fullmatch(task_id):
        raise ValueError("invalid_goldbach_task")
    return await run_in_threadpool(task_reminders.prepare, owner, desk, task_id)


@mcp.tool()
async def task_reminder_status(reminder_id: str) -> dict:
    """Read this account's reminder and whether the scheduled job should stop."""
    owner = binding_guard()[0]
    return await run_in_threadpool(task_reminders.read, owner, uuid.UUID(reminder_id))


@mcp.tool()
async def report_task_work(reminder_id: str, scheduler_ref: str, state: str, request_id: str, progress_summary: str = "") -> dict:
    """Record a scheduled check. Use ready before claiming, otherwise working or paused based on actual activity."""
    owner = binding_guard()[0]
    return await run_in_threadpool(task_reminders.report, owner, uuid.UUID(reminder_id),
                                   scheduler_ref, state, uuid.UUID(request_id), progress_summary)


async def frozen_open_task(desk, task_id, statement_sha256, *, for_submission=False):
    if lean_review.direct_intake_enabled():
        if os.environ.get("AI4S_GRACE_ENFORCED") == "1":
            await run_in_threadpool(check_task_admission,desk,task_id,statement_sha256,for_submission=for_submission)
        with connection() as db:
            return local_task_package(db,desk,task_id,statement_sha256,for_submission=for_submission)
    task = await read_task(desk, task_id)
    if task["resolution_status"] == "resolved":
        raise ValueError("goldbach_task_already_resolved")
    if "grace" in task and not for_submission:
        raise ValueError("grace_period_no_new_work")
    if task["statement_status"] != "upstream" or not task["file"] or task["imports"] is None:
        raise ValueError("goldbach_task_details_unavailable")
    if statement_sha256 and task["statement_hash"] != statement_sha256:
        raise ValueError("goldbach_task_statement_changed")
    package = {key: task[key] for key in ("task_id", "statement", "module", "file", "imports")}
    package["statement_sha256"] = task["statement_hash"]
    return package


@mcp.tool()
async def declare_task_work(desk: str, task_id: str, statement_sha256: str = "", reminder_id: str = "", kind: str = "prove") -> dict:
    """Declare local proof work. A recent first scheduled check for this task is required."""
    owner = binding_guard()[0]
    if not reminder_id:
        raise ValueError("ai4s_task_reminder_required")
    reminder = uuid.UUID(reminder_id)
    package = await frozen_open_task(desk, task_id, statement_sha256)
    package = task_work.for_kind(package, kind)
    result = await run_in_threadpool(task_work.declare, owner, desk, package, reminder)
    return {**result, "goldbach_service": goldbach_service_status()}


@mcp.tool()
async def claim_goldbach_task(desk: str, candidates: list[str], request_id: str, kind: str = "prove",
                              reminder_id: str = "") -> dict:
    """Compatibility entry point. Replay a saved historical lease or declare work locally for one exact proof task."""
    owner = binding_guard()[0]
    previous = await run_in_threadpool(task_work.previous_claim, owner, desk, candidates, kind, uuid.UUID(request_id))
    if previous:
        return previous
    if len(candidates) != 1 or kind not in {"prove","refute"}:
        raise ValueError("use_declare_task_work_for_one_proof_task")
    return await declare_task_work(desk, candidates[0], reminder_id=reminder_id, kind=kind)


@mcp.tool()
async def release_goldbach_claim(claim_id: str, reason: str = "abandoned") -> dict:
    """Stop your AI4S work declaration, or return an existing unsubmitted Goldbach lease."""
    owner = binding_guard()[0]
    return await run_in_threadpool(task_work.stop, owner, uuid.UUID(claim_id), reason)


@mcp.tool()
async def restore_goldbach_claim(desk: str, task_id: str, kind: str, lease_token: str) -> dict:
    """Import an existing unsubmitted lease for the verified contributor. Prefer resume_local_goldbach_claim on stdio clients."""
    owner,binding,*_ = binding_guard()
    return await run_in_threadpool(goldbach.restore_claim,owner,binding,desk,task_id,kind,lease_token)


@mcp.tool()
async def start_goldbach_lease_recovery(desk: str, task_id: str, kind: str = "prove") -> dict:
    """Get the main site's secret Gist challenge to return one lost, unsubmitted lease."""
    owner,binding,*_ = binding_guard()
    scope = goldbach.recovery_scope(owner,binding,desk,task_id,kind)
    return await run_in_threadpool(goldbach.desk_call,desk,"recover-challenge",scope)


@mcp.tool()
async def finish_goldbach_lease_recovery(desk: str, task_id: str, kind: str, challenge: str,
                                         expires_at: int, gist: str, reason: str = "abandoned") -> dict:
    """After member consent, return exactly the specified lost lease using the official signed challenge."""
    owner,binding,*_ = binding_guard()
    scope = goldbach.recovery_scope(owner,binding,desk,task_id,kind)
    match = goldbach.GIST.fullmatch(gist.strip())
    if not match or not goldbach.TOKEN.fullmatch(challenge) or reason not in goldbach.RELEASE_REASONS:
        raise ValueError("invalid_goldbach_recovery_request")
    return await run_in_threadpool(goldbach.desk_call,desk,"recover",
        {**scope,"challenge":challenge,"gist":match[1],"expires_at":expires_at,"reason":reason})


@mcp.tool()
async def reset_goldbach_submission(activity_id: str) -> dict:
    """Open a revised submission attempt for a failed activity on its existing AW. Replay using the original activity ID."""
    owner,*_ = binding_guard()
    return await run_in_threadpool(task_work.reset_submission,owner,uuid.UUID(activity_id))


@mcp.tool()
async def submit_goldbach_proof(claim_id: str, source_file_version: str, request_id: str,
                               model: str, harness: str, harness_version: str = "unknown",
                               kproof_file_version: str = "", peak_memory_bytes: int | None = None) -> dict:
    """Submit one AI4S activity ID or a historical claim. Uses the configured intake route and preserves the original route on retry.

    Upload the Lean source. A matching .kproof is optional; source-only submissions require three source reviews. If measured locally, include the peak memory in bytes.
    """
    owner, binding, *_ = binding_guard()
    agent = {"model": model, "harness": harness, "harness_version": harness_version}
    notice = goldbach_service_status()
    try:
        result = await run_in_threadpool(task_work.submit, owner, binding, uuid.UUID(claim_id),
                                         source_file_version, kproof_file_version, uuid.UUID(request_id), agent,
                                         peak_memory_bytes)
    except goldbach.DeskError as error:
        if notice["status"] == "maintenance_planned" and (
            error.http_status in {502, 503, 504} or str(error) == "goldbach_upstream_unavailable"
        ):
            raise ValueError(f"{error}. {notice['message']}") from error
        raise
    return {**result, "goldbach_service": notice}


@mcp.tool()
async def submit_completed_proof(work_no: str, desk: str, task_id: str, statement_sha256: str,
                                 source_file_version: str, request_id: str, model: str, harness: str,
                                 kproof_file_version: str = "", harness_version: str = "unknown",
                                 peak_memory_bytes: int | None = None, kind: str = "prove") -> dict:
    """Submit a finished proof without prior claim or heartbeat. Use a Goldbach AW and immutable source AF, optionally a certificate AF.
    Pin the original task hash. Set kind=refute for a proof of the negation. Optionally attach measured local peak memory in bytes. Replay the same request UUID and inputs.
    """
    owner, binding, _, role = binding_guard()
    if "submit_goldbach_proof" not in allowed_tools(role, {"submit_goldbach_proof"}):
        raise ValueError("tool_permission_denied")
    key = uuid.UUID(request_id)
    lean_review.validate_peak_memory(peak_memory_bytes)
    if not SHA256.fullmatch(statement_sha256) or not PUBLIC_TASK_ID.fullmatch(task_id):
        raise ValueError("invalid_goldbach_task_or_statement_hash")
    agent = {"model":model,"harness":harness,"harness_version":harness_version}
    if any(not goldbach.AGENT_LABEL.fullmatch(value) for value in agent.values()):
        raise ValueError("invalid_goldbach_agent_metadata")
    digest = task_work.completed_digest(work_no, desk, task_id, statement_sha256,
                                        source_file_version, kproof_file_version, agent, peak_memory_bytes, kind)
    with connection() as db:
        ident = task_work.find_completed_submission(db,owner,key,digest)
    if not ident:
        package = await frozen_open_task(desk,task_id,statement_sha256,for_submission=True)
        package = task_work.for_kind(package, kind)
        ident = await run_in_threadpool(task_work.reserve_completed_submission, owner,binding,work_no,desk,
                                        package,source_file_version,kproof_file_version,key,digest)
    return await submit_goldbach_proof(str(ident),source_file_version,request_id,model,harness,
                                       harness_version,kproof_file_version,peak_memory_bytes)


@mcp.tool()
def read_goldbach_ci_receipt(submission_id: str) -> dict:
    """Read your formal CI verdict, GitHub publication receipt and official points settlement."""
    owner,binding,*_ = binding_guard()
    return goldbach.direct_receipts(owner,submission_id,binding)


@mcp.tool()
async def goldbach_submission_status(claim_id: str) -> dict:
    """Read one AI4S activity or historical claim and its independent and official verification results."""
    owner,binding,*_ = binding_guard()
    if goldbach.ID.fullmatch(claim_id):
        view = await run_in_threadpool(goldbach.direct_receipts,owner,claim_id,binding)
        with connection() as db:
            review = db.execute("""SELECT j.phase,j.reason,j.id,w.descriptor->'github_pr' FROM lean_review_jobs j
                JOIN goldbach_web_intakes w ON w.submission_id=j.web_submission_id
                JOIN goldbach_links l ON l.github_uid=j.contributor_uid
                JOIN github_verified_bindings v ON v.github_uid=l.github_uid
                WHERE j.web_submission_id=%s AND l.owner=%s AND v.binding_id=%s""",(claim_id,owner,binding)).fetchone()
        formal=(view["receipt"] or {}).get("verdict")
        state={"ACCEPTED":"ci_accepted","REJECTED":"ci_rejected","ERROR":"ci_error"}.get(formal)
        if review:
            state=state or {"reviewing":"reviewing","pool_passed":"awaiting_ci_verdict"}.get(review[0],"review_not_released")
            view.update(review_id=str(review[2]),review_reason=review[1],
                        origin="goldbach_github_pr" if review[3] else "goldbach_website")
            if review[3]:
                view["github_pr"]=review[3]
        return {**view,"state":state or "awaiting_ci_verdict","verdict":{"ACCEPTED":"passed","REJECTED":"failed"}.get(formal)}
    claim = uuid.UUID(claim_id)
    status = await run_in_threadpool(task_work.status, owner, claim)
    if status.get("verdict") == "passed":
        official_claim_id = status.get("official_claim_id") or claim
        with connection() as db:
            desk = db.execute("SELECT desk FROM goldbach_claims WHERE id=%s AND owner=%s",
                              (official_claim_id, owner)).fetchone()
        if desk:
            official = status.get("main_site", status)
            status["score"] = (await member_goldbach_profile(owner, desk[0], official.get("finished_at")))["score"]
    return status


@mcp.tool()
def configure_lean_review_worker(user_id: str, pool: str, mode: str, public_key: str,
                                 verifier_sha256: str, enabled: bool = True) -> dict:
    """Administrators enroll an approved member's Ed25519 key and measured verifier profile in one pool."""
    admin_guard()
    return lean_review.configure_worker(uuid.UUID(user_id),pool,mode,public_key,verifier_sha256,enabled)


@mcp.tool()
def configure_lean_review_policy(request_id: str, max_submissions_per_account_hour: int | None,
                                 max_inflight_per_account: int | None, points_per_correct_review: int | None,
                                 audit_sample_percent: int | None = None) -> dict:
    """Set submission limits, reviewer awards, and the percent of decided jobs sent to CI audits. Null disables."""
    administrator = admin_guard()[0]
    return lean_review.configure_policy(administrator,uuid.UUID(request_id),max_submissions_per_account_hour,
                                        max_inflight_per_account,points_per_correct_review,audit_sample_percent)


@mcp.tool()
def lean_review_operations_status() -> dict:
    """Read enabled review pools, whether their modes meet the quorum, and settled reviewer totals."""
    admin_guard()
    return {**lean_review_pool_status(), **lean_review.operations_status()}


@mcp.tool()
def request_lean_review_audit(review_id: str) -> dict:
    """Queue a private authoritative CI recheck of a decided review without changing its release."""
    administrator = admin_guard()[0]
    return lean_audit.request(uuid.UUID(review_id),administrator)


@mcp.tool()
def lean_review_audit_status(review_id: str) -> dict:
    """Read a requested review audit, including its frozen artifact hashes and independent results."""
    admin_guard()
    return lean_audit.status(uuid.UUID(review_id))


@mcp.tool()
def configure_lean_review_quality(request_id: str, calibration_percent: int | None, pause_after: int | None,
                                 retire_after: int | None) -> dict:
    """Set the rate for control examples and the verified-error pause and retirement thresholds."""
    return review_quality.configure(admin_guard()[0],uuid.UUID(request_id),calibration_percent,pause_after,retire_after)


@mcp.tool()
def set_lean_review_control_case(review_id: str, enabled: bool = True) -> dict:
    """Choose an independently audited proof as a hidden calibration example."""
    return review_quality.set_case(uuid.UUID(review_id),admin_guard()[0],enabled)


@mcp.tool()
def start_lean_review_requalification(user_id: str) -> dict:
    """Open a new qualification attempt for a paused member."""
    return review_quality.start_requalification(uuid.UUID(user_id),admin_guard()[0])


@mcp.tool()
def my_lean_review_quality() -> dict:
    """Read your current eligibility for real review assignments."""
    return review_quality.status(binding_guard()[0])


def review_actor():
    actor = binding_guard()
    state = environment_state(actor[1])
    if not state["verified"]:
        raise ValueError(state["status"])
    return actor[0],actor[1],state["manifest"]


@mcp.tool()
def my_lean_review_receipts(before: int = 0, limit: int = 25) -> dict:
    """Read my signed review contributions, matching official CI result and pending settlement."""
    return lean_review.contributions(binding_guard()[0], before, limit)


@mcp.tool()
def claim_lean_review(source_match: bool = False) -> dict:
    """Claim one review from your administrator-enrolled pool and get scoped artifact download paths."""
    return lean_review.claim(*review_actor(), source_match=source_match)


@mcp.tool()
def record_lean_review(assignment_id: str, verdict: str, evidence_sha256: str, signature: str,
                       rebuilt_kproof_sha256: str = "") -> dict:
    """Submit a signed runner receipt bound to one assignment and its frozen inputs."""
    return lean_review.record(*review_actor(),uuid.UUID(assignment_id),verdict,evidence_sha256,signature,rebuilt_kproof_sha256)


@mcp.tool()
def goldbach_import_status() -> dict:
    """Read import metadata, including snapshot times. Internal datasets are shown to administrators only."""
    user = binding_guard()
    result = goldbach_import.summary(include_restricted=user[3] == "admin")
    if user[3] != "admin":
        result.pop("relation_bytes", None)
    return result


@mcp.tool()
def read_goldbach_import(desk: str = "goldbach", dataset: str = "scores",
                         github_handle: str = "", limit: int = 20, offset: int = 0) -> dict:
    """Read one stored snapshot. Scores and public_tasks are public; private identity and assignments are admin-only."""
    binding_guard()
    if dataset in goldbach_import.RESTRICTED:
        admin_guard()
    return goldbach_import.browse(desk, dataset, limit, offset, github_handle)


@mcp.tool()
async def goldbach_rankings(desk: str, mode: str = "all_time", offset: int = 0, limit: int = 20) -> dict:
    """Read officially credited points by contributor, model, provider, or harness."""
    binding_guard()
    if mode not in {"all_time", "hour", "models", "providers", "harnesses"} or not 0 <= offset <= 10000 or not 1 <= limit <= 50:
        raise ValueError("invalid_goldbach_ranking_page")
    with connection() as db:
        if not db.execute("SELECT 1 FROM catalogue_tasks WHERE desk=%s LIMIT 1", (desk,)).fetchone():
            raise ValueError("unknown_desk")
    url = desk_api(desk, "rankings", mode=mode, offset=offset, limit=limit)
    data, checked = await public_response(url)
    if not data or data.get("mode") != mode or not isinstance(data.get("items"), list):
        raise ValueError("goldbach_rankings_unavailable")
    return {**data, "desk": desk, "source": url, "checked_at": checked}


async def read_member_score(desk, handle, since=None):
    async def page(offset):
        url = desk_api(desk, "rankings", mode="all_time", offset=offset, limit=50)
        data, checked = await public_response(url)
        checked_at = datetime.fromisoformat(checked)
        if since and checked_at < since:
            data, checked = await public_response(url, fresh=True)
            checked_at = datetime.fromisoformat(checked)
        total = data.get("total") if data else None
        items = data.get("items") if data else None
        if (type(total) is not int or not 0 <= total <= 10_000 or data.get("mode") != "all_time"
                or data.get("offset") != offset or not isinstance(items, list)
                or len(items) != min(50, max(0, total - offset))):
            raise ValueError("goldbach_rankings_unavailable")
        return total, items, checked_at

    async with asyncio.timeout(12):
        total, first, checked_at = await page(0)
        seen = set()
        pages = [(total, first, checked_at)]
        offset = 0
        while pages:
            for page_total, entries, checked in pages:
                if page_total != total:
                    raise ValueError("goldbach_rankings_changed")
                checked_at = min(checked_at, checked)
                for position, entry in enumerate(entries, offset + 1):
                    name = entry.get("handle") if isinstance(entry, dict) else None
                    if not isinstance(name, str) or name in seen:
                        raise ValueError("goldbach_rankings_changed")
                    seen.add(name)
                    if name.casefold() == handle.casefold():
                        points, accepted = entry.get("points"), entry.get("accepted")
                        cuts = entry.get("cuts", 0)
                        if any(type(value) is not int or not 0 <= value < 2**63 for value in (points, accepted, cuts)):
                            raise ValueError("goldbach_rankings_unavailable")
                        return points, accepted, position, checked_at, cuts
                offset += 50
            next_offsets = range(offset, min(offset + 200, total), 50)
            pages = await asyncio.gather(*(page(start) for start in next_offsets))
        return None, None, None, checked_at, None


async def member_goldbach_profile(owner, desk, finished_at=None):
    source = desk_api(desk, "rankings", mode="all_time")
    now = datetime.now(timezone.utc)
    since = (datetime.fromtimestamp(finished_at, timezone.utc)
             if type(finished_at) is int and 0 < finished_at <= now.timestamp() else None)
    with connection() as db:
        identity = goldbach.linked_identity(db, owner)
        if not identity["linked"]:
            return {"ai4s_user_id": str(owner), **identity,
                    "score": {"desk": desk, "state": "unlinked", "points": 0, "accepted": 0, "cuts": 0,
                              "ranked": None, "rank": None, "source": None, "checked_at": None}}
        uid, handle = identity["github_uid"], identity["handle"]
        if not db.execute("SELECT 1 FROM catalogue_tasks WHERE desk=%s LIMIT 1", (desk,)).fetchone():
            return {"ai4s_user_id": str(owner), **identity,
                    "score": {"desk": desk, "state": "unavailable", "source": source}}
        saved = db.execute("""SELECT points,accepted,rank,checked_at,cuts FROM goldbach_member_scores
            WHERE owner=%s AND desk=%s AND github_uid=%s AND handle=%s""", (owner, desk, uid, handle)).fetchone()
    cutoff = now - timedelta(minutes=3)
    if since:
        cutoff = max(cutoff, since)
    state = "current"
    if not saved or saved[3] < cutoff:
        try:
            score = await read_member_score(desk, handle, since)
        except (ValueError, TimeoutError):
            state = "stale" if saved else "unavailable"
        else:
            with connection() as db:
                db.execute("""INSERT INTO goldbach_member_scores AS old
                    (owner,desk,github_uid,handle,points,accepted,rank,checked_at,cuts)
                    SELECT owner,%s,github_uid,handle,%s,%s,%s,%s,%s FROM goldbach_links
                    WHERE owner=%s AND github_uid=%s AND handle=%s
                    FOR SHARE
                    ON CONFLICT (owner,desk) DO UPDATE SET
                        github_uid=excluded.github_uid,handle=excluded.handle,points=excluded.points,
                        accepted=excluded.accepted,rank=excluded.rank,checked_at=excluded.checked_at,cuts=excluded.cuts
                    WHERE old.checked_at<=excluded.checked_at OR old.handle<>excluded.handle""",
                           (desk, *score, owner, uid, handle))
                identity = goldbach.linked_identity(db, owner)
                if not identity["linked"] or (identity["github_uid"], identity["handle"]) != (uid, handle):
                    return {"ai4s_user_id": str(owner), **identity, "score": None}
                saved = db.execute("""SELECT points,accepted,rank,checked_at,cuts FROM goldbach_member_scores
                    WHERE owner=%s AND desk=%s AND github_uid=%s AND handle=%s""",
                                   (owner, desk, uid, handle)).fetchone()
    points, accepted, rank, checked_at, cuts = saved or (None, None, None, None, None)
    return {"ai4s_user_id": str(owner), **identity,
            "score": {"desk": desk, "state": state, "ranked": rank is not None if saved else None,
                      "points": points, "accepted": accepted, "cuts": cuts, "rank": rank, "source": source,
                      "checked_at": checked_at.isoformat() if checked_at else None}}


async def member_goldbach_profiles(owner):
    with connection() as db:
        other_desks = db.execute("SELECT DISTINCT desk FROM catalogue_tasks WHERE desk<>'goldbach' ORDER BY desk").fetchall()
    desks = ["goldbach", *(desk for desk, in other_desks)]
    profiles = await asyncio.gather(*(member_goldbach_profile(owner, desk) for desk in desks))
    primary = profiles[0]
    account = (primary.get("github_uid"), primary.get("handle"))
    return {**primary, "scores": [
        profile["score"] for profile in profiles
        if profile["score"] is not None and (profile.get("github_uid"), profile.get("handle")) == account
    ]}


@mcp.tool()
async def my_goldbach_profile(desk: str = "") -> dict:
    """Read your official all-time points and rank. Omit desk for separate per-desk results in scores.

    Present each desk's score in scores separately. The legacy score field shows Goldbach on
    all-desk queries. Pass a desk slug to get only that desk in score.
    """
    owner = binding_guard()[0]
    return await (member_goldbach_profile(owner, desk) if desk else member_goldbach_profiles(owner))


async def refresh_accepted_member_scores(accepted):
    profiles = await asyncio.gather(*(member_goldbach_profile(owner, desk, finished_at)
                                     for (owner, desk), finished_at in accepted.items()))
    return {"score_profiles_checked": len(profiles), "scores_current": sum(
        (profile["score"] or {}).get("state") == "current" for profile in profiles)}


def selection_load(row):
    counts = (row["active_claims"], row["pending_verifications"])
    return sum(counts) if all(type(count) is int and count >= 0 for count in counts) else float("inf")


def local_task_list(desk, mode, sort, offset, limit):
    offset = offset or 0
    ordering = {"random":"random()", "points_desc":"points DESC NULLS LAST,task_id",
                "points_asc":"points ASC NULLS LAST,task_id",
                "recommended":"working_count,points ASC NULLS LAST,task_id" if mode=="practical" else "task_id"}
    with connection() as db:
        counts = db.execute("""SELECT count(*),count(target_descriptor),
            count(*) FILTER (WHERE NOT upstream_verified AND grace IS NULL AND target_descriptor->>'open'='true'),
            count(*) FILTER (WHERE NOT upstream_verified AND grace IS NULL AND target_descriptor->>'open'='true'
                AND target_descriptor->>'category'='candidate'),max(target_observed_at)
            FROM catalogue_tasks WHERE desk=%s""",(desk,)).fetchone()
        if not counts[0]:
            raise ValueError("unknown_desk")
        rows = db.execute(f"""WITH working AS (
            SELECT a.task_id,count(DISTINCT a.owner) AS n FROM ai4s_task_work a {task_work.WORKING_ACTIVITY_JOIN}
            WHERE a.desk=%s AND {task_work.WORKING_ACTIVITY_CONDITION} GROUP BY a.task_id)
            SELECT t.task_id,t.target_descriptor,t.target_observed_at,
                (t.target_descriptor->'info'->>'points')::numeric AS points,coalesce(w.n,0) AS working_count
            FROM catalogue_tasks t LEFT JOIN working w ON w.task_id=t.task_id
            WHERE t.desk=%s AND NOT t.upstream_verified AND t.grace IS NULL
            AND t.target_descriptor->>'open'='true' AND (%s='all' OR t.target_descriptor->>'category'='candidate')
            ORDER BY {ordering[sort]} LIMIT %s OFFSET %s""",
            (desk,task_reminders.FRESH_FOR,desk,mode,limit,offset)).fetchall()
    items = []
    for ident, target, observed, _, working in rows:
        info = target.get("info",{})
        source = desk_api(desk,"task",lemma=ident)
        items.append({"task_id":ident,"plain_statement":info.get("plain_statement"),"resolution_status":"open",
                      "selection_category":target.get("category","unassessed"),"selection_reason":target.get("reason"),
                      "role":info.get("role"),"track":info.get("track"),"challenge_only":info.get("challenge_only") is True,
                      "active_claims":info.get("active_claims"),"pending_verifications":info.get("pending_verifications"),
                      "ai4s_working_count":working,"data_state":"snapshot",
                      **score_fields(info,source,observed.isoformat(),"not_reported")})
    available = counts[3] if mode=="practical" else counts[2]
    return {"desk":desk,"available":available,"tasks":items,"mode":mode,"sort":sort,
            "sort_scope":"synced_open_tasks","selection_state":"candidates_found" if items else "empty_page",
            "screened":counts[0],"synced_descriptors":counts[1],"excluded":{"descriptor_missing":counts[0]-counts[1]},
            "next_offset":offset+limit if offset+limit<available else None,"partial_sample":counts[1]<counts[0],
            "source":"ai4s_catalogue","checked_at":counts[4].isoformat() if counts[4] else None,
            "goldbach_service":goldbach_service_status()}


@mcp.tool()
async def list_available_tasks(desk: str, mode: str = "practical", sort: str = "recommended",
                              offset: int | None = None, limit: int = 20) -> dict:
    """Select live claim candidates. Sort sampled rows by recommended, random, points_desc, or points_asc.
    The default practical mode excludes research and challenge tasks. Use mode=all to browse those
    explicitly. Offset chooses a specific upstream window. An empty practical result is valid."""
    if mode not in ("practical", "all") or sort not in ("recommended", "random", "points_desc", "points_asc"):
        raise ValueError("invalid_task_selection")
    if not 1 <= limit <= 50 or offset is not None and not 0 <= offset <= 50_000:
        raise ValueError("invalid_task_selection")
    if lean_review.direct_intake_enabled():
        return await run_in_threadpool(local_task_list,desk,mode,sort,offset,limit)
    with connection() as db:
        if not db.execute("SELECT 1 FROM catalogue_tasks WHERE desk=%s LIMIT 1", (desk,)).fetchone():
            raise ValueError("unknown_desk")

    page_size = 100
    first_offset = offset or 0
    source = desk_api(desk, "tasks", limit=page_size, offset=first_offset)
    data, checked = await public_response(source)
    if not data or not isinstance(data.get("tasks"), list):
        notice = goldbach_service_status()
        if notice["status"] == "maintenance_planned":
            raise ValueError("upstream_tasks_unavailable. " + notice["message"])
        raise ValueError("upstream_tasks_unavailable")

    available = data.get("available")
    pages = [(first_offset, source, checked, data["tasks"])]
    partial = False
    if offset is None and type(available) is int and available > page_size:
        last_start = min(available - page_size, 50_000)
        later = (secrets.randbelow((last_start + page_size - 1) // page_size) * page_size + page_size
                 if sort == "random" else last_start)
        later = min(later, last_start)
        later_source = desk_api(desk, "tasks", limit=page_size, offset=later)
        later_data, later_checked = await public_response(later_source)
        if later_data and isinstance(later_data.get("tasks"), list):
            pages.append((later, later_source, later_checked, later_data["tasks"]))
        else:
            partial = True

    tasks = []
    seen = set()
    excluded = Counter()
    for _, page_source, page_checked, rows in pages:
        for row in rows:
            task_id = row.get("id") if isinstance(row, dict) else None
            if not isinstance(task_id, str) or not PUBLIC_TASK_ID.fullmatch(task_id) or task_id in seen:
                continue
            seen.add(task_id)
            if resolution_status(row) == "resolved" or row.get("claims_closed") is True:
                excluded["resolved_or_closed"] += 1
                continue
            category, reason = task_selection(row)
            if mode == "practical" and category != "candidate":
                excluded[reason] += 1
                continue
            tasks.append({"task_id": task_id, "plain_statement": row.get("plain_statement"),
                          "resolution_status": "open", "track": row.get("track"), "role": row.get("role"),
                          "selection_category": category, "selection_reason": reason,
                          "challenge_only": row.get("challenge_only") is True,
                          "active_claims": row.get("active_claims"),
                          "pending_verifications": row.get("pending_verifications"),
                          **score_fields(row, page_source, page_checked, "not_reported")})

    working = await run_in_threadpool(task_work.count_working, desk, [row["task_id"] for row in tasks])
    for row in tasks:
        row["ai4s_working_count"] = working.get(row["task_id"], 0)
    if sort == "random":
        secrets.SystemRandom().shuffle(tasks)
    elif sort in ("points_asc", "points_desc"):
        direction = -1 if sort == "points_desc" else 1
        tasks.sort(key=lambda row: (row["upstream_points"] is None,
                                   direction * (row["upstream_points"] or 0), row["task_id"]))
    elif mode == "practical":
        tasks.sort(key=lambda row: (row["ai4s_working_count"], selection_load(row), row["upstream_points"] is None,
                                   row["upstream_points"] or 0, row["task_id"]))
    next_offset = first_offset + page_size
    sampled_offsets = {page[0] for page in pages}
    while next_offset in sampled_offsets:
        next_offset += page_size
    if next_offset > 50_000 or type(available) is int and next_offset >= available:
        next_offset = None
    state = ("upstream_empty" if available == 0 else "candidates_found" if tasks
             else "no_recommended_in_sample" if mode == "practical" else "empty_page")
    return {"desk": desk, "available": available, "tasks": tasks[:limit], "mode": mode,
            "sort": sort, "sort_scope": "sampled_live_candidates",
            "selection_state": state, "sampled_offsets": sorted(sampled_offsets), "screened": len(seen),
            "excluded": dict(excluded), "next_offset": next_offset, "partial_sample": partial,
            "source": source, "checked_at": checked, "goldbach_service": goldbach_service_status()}


@mcp.tool()
async def search_tasks(desk: str, query: str = "", limit: int = 20, offset: int = 0) -> list[dict]:
    """Search Goldbach and report open, resolved or unknown. Use list_available_tasks when choosing a task to claim."""
    binding_guard()
    if not 1 <= limit <= 100 or not 0 <= offset <= 50_000 or len(query) > 200:
        raise ValueError("invalid_query")
    page_size = 48
    live_rows = []
    for page in range(offset // page_size + 1, (offset + limit - 1) // page_size + 2):
        url = desk_api(desk, "task-page", lang="zh", q=query, page=page, limit=page_size)
        if lean_review.direct_intake_enabled():
            break
        result, checked = await public_response(url, fresh=True)
        if not result or not isinstance(result.get("gaps"), list) or type(result.get("total")) is not int:
            break
        if (page - 1) * page_size >= result["total"]:
            return live_rows[offset % page_size:][:limit]
        for item in result["gaps"]:
            name = item.get("plain_statement") or {}
            resolution = resolution_status(item)
            live_rows.append({"task_id": item["id"], "title": name.get("zh") or name.get("en"),
                              "has_statement": True, "upstream_verified": bool(item.get("proved")),
                              "resolution_status": resolution,
                              "data_state": "live", **score_fields(item, url, checked, "not_reported", resolution)})
    else:
        return live_rows[offset % page_size:][:limit]
    with connection() as db:
        rows = db.execute("""SELECT task_id,title,statement IS NOT NULL,upstream_verified,target_descriptor,
            target_observed_at FROM catalogue_tasks WHERE desk=%s AND
            (strpos(lower(task_id),lower(%s))>0 OR strpos(lower(title),lower(%s))>0)
            ORDER BY task_id LIMIT %s OFFSET %s""",(desk,query,query,limit,offset)).fetchall()
        source = db.execute("""SELECT coalesce(m.checked_at,s.captured_at) FROM catalogue_source s
            LEFT JOIN catalogue_live_manifests m ON m.desk=%s WHERE s.id=1""", (desk,)).fetchone()
    results = []
    for task_id,title,has_body,verified,target,observed in rows:
        info = (target or {}).get("info")
        resolution = "resolved" if verified else resolution_status(info)
        captured = observed or (source[0] if source else None)
        stamp = captured.isoformat() if captured else None
        results.append({"task_id":task_id,"title":title,"has_statement":has_body,"upstream_verified":verified,
                        "resolution_status":resolution,"data_state":"snapshot","captured_at":stamp,
                        **score_fields(info,desk_api(desk,"task",lemma=task_id),stamp,"not_reported",resolution)})
    return results


@mcp.tool()
async def read_task(desk: str, task_id: str) -> dict:
    """Read a public frozen statement, resolution status, score and claim counts before CI admission."""
    if not PUBLIC_TASK_ID.fullmatch(task_id):
        raise ValueError("invalid_goldbach_task")
    with connection() as db:
        row = db.execute("""SELECT title,statement_hash,statement,upstream_verified,target_descriptor,target_observed_at,grace
            FROM catalogue_tasks WHERE desk=%s AND task_id=%s""",(desk,task_id)).fetchone()
    url = desk_api(desk, "task", lemma=task_id)
    if lean_review.direct_intake_enabled():
        if not row:
            raise ValueError("unknown_task")
        title,digest,statement,verified,target,observed,grace = row
        checked = observed.isoformat() if observed else None
        target = target or {}
        info = {**target.get("info",{}), **({"grace": grace} if grace else {})}
        resolution = "resolved" if verified else resolution_status(info)
        reported = [type(info.get(k)) is int for k in ("active_claims","pending_verifications")]
        working = await run_in_threadpool(task_work.count_working,desk,[task_id])
        return {"desk":desk,"task_id":task_id,"title":title,"statement_hash":digest,"statement":statement,
                "file":target.get("file"),"module":target.get("module"),"imports":target.get("imports"),
                "statement_status":"snapshot" if statement else "unavailable","captured_at":checked,
                "active_claims":info.get("active_claims"),"pending_verifications":info.get("pending_verifications"),
                "claim_counts_status":("not_reported","partial","reported")[sum(reported)],"claims_source":url,
                "claims_checked_at":checked,"resolution_status":resolution,"resolution_source":"snapshot",
                "upstream_verified":verified,"ai4s_working_count":working.get(task_id,0),
                "upstream_references":task_upstream_references(info),"data_state":"snapshot",
                **score_fields(info,url,checked,"not_reported",resolution)}
    row = row[:4] if row else None
    data, checked = await public_response(url, fresh=bool(token_context.get()))
    matched = None
    missing = "upstream_unavailable"
    upstream_task = data if data and data.get("id") == task_id else None
    digest = row[1] if row else None
    if upstream_task is not None:
        statement = upstream_task.get("statement")
        if isinstance(statement, str):
            measured = hashlib.sha256(statement.encode()).hexdigest()
            if measured != digest:
                manifest, _ = await public_response(desk_api(desk, "catalogue-status", view="compact"), fresh=bool(token_context.get()))
                try:
                    _, entries, _ = verified_manifest(manifest)
                    digest = next((record[2] for record in entries if record[0] == task_id), None)
                except ValueError:
                    digest = None
            if measured == digest:
                matched = upstream_task
        if matched is None:
            missing = "statement_mismatch"
    if row is None and matched is None:
        raise ValueError("unknown_task")
    counts = {}
    for name in ("active_claims", "pending_verifications"):
        value = upstream_task.get(name) if upstream_task else None
        counts[name] = value if type(value) is int and value >= 0 else None
    known_counts = sum(value is not None for value in counts.values())
    counts_status = {0: "not_reported", 1: "partial", 2: "reported"}[known_counts]
    if upstream_task is None:
        counts_status = "upstream_unavailable"
    title, snapshot_hash, snapshot_statement, verified = row or (None, None, None, False)
    if matched:
        labels = matched.get("plain_statement") or {}
        title = labels.get("zh") or labels.get("en") or title
        if type(matched.get("proved")) is bool:
            verified = matched["proved"]
        statement = matched["statement"]
        with connection() as db:
            store_task_details(db,desk,task_id,digest,matched,title,checked)
    else:
        statement, digest = snapshot_statement, snapshot_hash
    statement_status = "upstream" if matched else "snapshot" if statement else missing
    captured_at = None
    if not matched:
        with connection() as db:
            source = db.execute("""SELECT coalesce(m.checked_at,s.captured_at) FROM catalogue_source s
                LEFT JOIN catalogue_live_manifests m ON m.desk=%s WHERE s.id=1""", (desk,)).fetchone()
        captured_at = source[0].isoformat() if source else None
    live_resolution = resolution_status(matched)
    resolution = live_resolution if live_resolution != "unknown" else resolution_status(None, verified)
    file = matched.get("file") if matched else None
    module = file[5:-5].replace("/", ".") if isinstance(file, str) and file.startswith("lean/") and file.endswith(".lean") else ""
    if not MODULE.fullmatch(module) or file != f"lean/{module.replace('.', '/')}.lean":
        file, module = None, None
    imports = matched.get("imports", []) if matched else None
    if not isinstance(imports, list) or any(not isinstance(name, str) or not MODULE.fullmatch(name) for name in imports):
        imports = None
    working = await run_in_threadpool(task_work.count_working, desk, [task_id])
    return {"desk":desk,"task_id":task_id, **score_fields(matched, url, checked, missing, resolution),
            "file":file, "module":module, "imports":imports, "ai4s_working_count":working.get(task_id, 0),
            **counts, "claim_counts_status": counts_status, "claims_source": url, "claims_checked_at": checked,
            "title": title, "statement_hash": digest, "statement": statement,
            "resolution_status": resolution, "resolution_source": "live" if live_resolution != "unknown"
            else "snapshot" if verified else None,
            "statement_status": statement_status, "captured_at": captured_at, "upstream_verified": verified,
            "upstream_references": task_upstream_references(matched)}


@mcp.tool()
async def task_claim_counts(desk: str, task_id: str) -> dict:
    """Get Goldbach's active unsubmitted claims and pending verifications for one task. A null count is unknown. Results can be cached for up to 3 minutes."""
    task = await read_task(desk, task_id)
    fields = ("desk", "task_id", "active_claims", "pending_verifications",
              "claim_counts_status", "claims_source", "claims_checked_at", "resolution_status", "ai4s_working_count")
    return {field: task[field] for field in fields}


@mcp.tool()
async def task_work_count(desk: str, task_id: str, include_workers: bool = False) -> dict:
    """Count AI4S and imported Goldbach workers separately. Maintainers and administrators may request names."""
    actor = binding_guard()
    if include_workers and actor[3] not in ("maintainer", "admin"):
        raise ValueError("task_workers_require_maintainer_or_admin")
    desk_path(desk, "task")
    if not PUBLIC_TASK_ID.fullmatch(task_id):
        raise ValueError("invalid_goldbach_task")
    local, upstream = await asyncio.gather(
        run_in_threadpool(task_work.list_working if include_workers else task_work.count_working,
                          desk, task_id if include_workers else [task_id]),
        run_in_threadpool(goldbach_import.task_workers, desk, task_id, include_workers=include_workers),
    )
    result = {"desk":desk,"task_id":task_id,
              "ai4s_working_count":len(local) if include_workers else local.get(task_id,0), **upstream}
    if include_workers:
        result["ai4s_workers"] = local
    return result


@mcp.tool()
async def task_reference_package(desk: str, task_id: str) -> dict:
    """Read the fixed task statement and pinned upstream files needed to prepare a proof locally."""
    binding_guard()
    task = await read_task(desk, task_id)
    if not task["statement"]:
        raise ValueError("statement_not_indexed")
    checkout = f'{REFERENCE["repository"]}/tree/{REFERENCE["revision"]}'
    return {"desk": desk, "task_id": task_id, "statement": task["statement"],
            "resolution_status": task["resolution_status"],
            "statement_sha256": task["statement_hash"], "upstream_points": task["upstream_points"],
            "upstream_task_url": task["points_source"], "repository_checkout": checkout,
            "baseline_source_revision": REFERENCE["revision"],
            "lean_toolchain": REFERENCE["lean_toolchain"], "proof_image": REFERENCE["proof_image"],
            "mathlib_revision": REFERENCE["dependencies"]["mathlib"],
            "participation_guide": checkout.replace("/tree/", "/blob/") + "/deploy/README.md",
            "environment_authority": REFERENCE["authority"]}


@mcp.tool()
def catalogue_stats() -> dict:
    """List the desks available to search, with snapshot totals and upstream revision."""
    with connection() as db:
        desks = db.execute("""SELECT t.desk,count(*),count(t.statement),m.checked_at FROM catalogue_tasks t
            LEFT JOIN catalogue_live_manifests m ON m.desk=t.desk GROUP BY t.desk,m.checked_at ORDER BY t.desk""").fetchall()
        src = db.execute("SELECT captured_at,source_commit FROM catalogue_source WHERE id=1").fetchone()
    return {"indexed": sum(row[1] for row in desks), "statements": sum(row[2] for row in desks), "desks": len(desks),
            "by_desk": [{"desk": desk, "indexed": total, "statements": statements,
                         "last_synced_at": checked.isoformat() if checked else None}
                        for desk, total, statements, checked in desks],
            "captured_at": src[0].isoformat() if src else None, "commit": src[1] if src else None}


@mcp.tool()
async def submit_feedback(title: str, body: str, request_id: str, public: bool = False,
                          issue_number: int = 0) -> dict:
    """Save a suggestion for AI4S maintainers and return its feedback number.

    Set public=True only for a member-approved public GitHub Issue or comment.
    Use the same request ID to retry the same submission.
    """
    owner, binding, *_ = binding_guard()
    key = uuid.UUID(request_id)
    title, body = title.strip(), body.strip()
    private = not public and not issue_number
    with connection() as db:
        saved = None
        if private:
            if not 1 <= len(title) <= 160 or not 1 <= len(body) <= 4000 or "\x00" in title + body:
                raise ValueError("invalid_feedback")
            if db.execute("SELECT 1 FROM github_bug_reports WHERE owner=%s AND request_id=%s",
                          (owner,key)).fetchone():
                raise ValueError("request_id_conflict")
            saved = db.execute("""INSERT INTO feedback(author,binding_id,request_id,title,body)
                VALUES (%s,%s,%s,%s,%s) ON CONFLICT(author,request_id) DO NOTHING
                RETURNING id,created_at,title,body""",(owner,binding,key,title,body)).fetchone()
        if saved is None:
            saved = db.execute("""SELECT id,created_at,title,body FROM feedback WHERE author=%s AND request_id=%s""",
                               (owner,key)).fetchone()
    if saved:
        if (title,body) != saved[2:] or issue_number:
            raise ValueError("request_id_conflict")
        return {"feedback_id":saved[0],"created_at":saved[1].isoformat(),"state":"recorded",
                "visibility":"maintainers","published":False}

    def publish(subject, text, number):
        return github_delivery.bug_report(owner,binding,key,subject,text,number)
    return await run_in_threadpool(issue_channel.submit,github_delivery.platform_repo(),publish,
                                   title,body,issue_number,public=public)


def maintainer_guard():
    if binding_guard()[3] not in ("maintainer", "admin"):
        raise ValueError("tool_permission_denied")


@mcp.tool()
def list_feedback(after: int = 0, limit: int = 25) -> dict:
    """Read member suggestions and historical private feedback. Maintainers and administrators only."""
    maintainer_guard()
    if not 0 <= after < 2**63 or not 1 <= limit <= 100:
        raise ValueError("invalid_page")
    with connection() as db:
        rows = db.execute("""SELECT id,author::text,binding_id::text,title,body,created_at
            FROM feedback WHERE id>%s ORDER BY id LIMIT %s""", (after, limit + 1)).fetchall()
    fields = ("feedback_id", "user_id", "binding_id", "title", "body", "created_at")
    reports = [dict(zip(fields, row)) for row in rows[:limit]]
    for report in reports:
        report["created_at"] = report["created_at"].isoformat()
    return {"reports": reports, "has_more": len(rows) > limit,
            "next_after": reports[-1]["feedback_id"] if reports else after}


@mcp.tool()
def list_chat_groups() -> list[dict]:
    """List the shared message archives and their imported record counts. Maintainers and administrators only."""
    maintainer_guard()
    with connection() as db:
        rows=db.execute("""SELECT g.slug,g.name,count(m.seq) FROM chat_groups g
            LEFT JOIN group_messages m ON m.group_slug=g.slug GROUP BY g.slug,g.name ORDER BY g.slug""").fetchall()
    return [dict(zip(("group","name","records"),row)) for row in rows]


@mcp.tool()
def read_group_messages(group: str, after: int = 0, query: str = "", limit: int = 25) -> dict:
    """Read or search one shared archive. Continue with next_after using the same group and filter."""
    maintainer_guard()
    if not 0 <= after < 2**63 or not 1 <= limit <= 100 or len(query)>200:
        raise ValueError("invalid_page")
    with connection() as db:
        if not db.execute("SELECT 1 FROM chat_groups WHERE slug=%s",(group,)).fetchone():
            raise ValueError("unknown_group")
        rows=db.execute("""SELECT seq,source_id,sent_at,sender,body,kind,timestamp_basis FROM group_messages
            WHERE group_slug=%s AND seq>%s AND
            (strpos(lower(body),lower(%s))>0 OR strpos(lower(sender),lower(%s))>0)
            ORDER BY seq LIMIT %s""",(group,after,query,query,limit+1)).fetchall()
    page=[dict(zip(("cursor","source_id","sent_at","sender","body","kind","timestamp_basis"),r)) for r in rows[:limit]]
    for item in page:
        item["sent_at"]=item["sent_at"].isoformat()
    return {"group":group,"messages":page,"has_more":len(rows)>limit,
            "next_after":page[-1]["cursor"] if page else after}


@mcp.tool()
async def list_live_chat_groups() -> dict:
    """List groups authorized for this AI4S deployment by its read-only message provider."""
    maintainer_guard()
    return await chat_data.list_groups()


@mcp.tool()
async def read_live_group_messages(group_id: str, before: int = 0, after: int = 0, limit: int = 25) -> dict:
    """Read recent, older (before), or newer (after) messages from an authorized live group."""
    maintainer_guard()
    return await chat_data.read_group(group_id,before,after,limit)


@mcp.tool()
def publish_task(desk: str, task_id: str, statement_sha256: str) -> dict:
    """Publish a fixed local task version. Maintainer binding required."""
    user=binding_guard()
    with connection() as db:
        row=db.execute("""SELECT statement_hash,statement,title FROM catalogue_tasks
                          WHERE desk=%s AND task_id=%s""",(desk,task_id)).fetchone()
        if not row or not row[1] or row[0]!=statement_sha256:
            raise ValueError("frozen_statement_required")
        pub=db.execute("""INSERT INTO publications(id,desk,task_id,statement_hash,statement,title,publisher)
            VALUES(%s,%s,%s,%s,%s,%s,%s) ON CONFLICT DO NOTHING RETURNING id""",
            (uuid.uuid4(),desk,task_id,*row,user[0])).fetchone()
        if not pub:
            pub=db.execute("SELECT id FROM publications WHERE desk=%s AND task_id=%s AND statement_hash=%s",
                           (desk,task_id,statement_sha256)).fetchone()
    return {"publication_id":str(pub[0]),"statement_sha256":statement_sha256}


@mcp.tool()
def list_publications(desk: str, after: int = 0, limit: int = 20) -> list[dict]:
    """Browse published task versions by desk; after is a row offset."""
    binding_guard()
    if not 0<=after<=1000000 or not 1<=limit<=100:raise ValueError("invalid_page")
    with connection() as db:
        rows=db.execute("""SELECT id::text,task_id,statement_hash,title FROM publications
            WHERE desk=%s ORDER BY created_at,id LIMIT %s OFFSET %s""",(desk,limit,after)).fetchall()
    return [dict(zip(("publication_id","task_id","statement_sha256","title"),r)) for r in rows]


@mcp.tool()
def record_submission_link(publication_id: str, proof_sha256: str, result_url: str, request_id: str,
                           artifact_file_version: str = "", work_no: str = "") -> dict:
    """Register the caller's proof hash and external run link. This does not confer a CI verdict."""
    user=binding_guard()
    pub=uuid.UUID(publication_id)
    key=uuid.UUID(request_id)
    link=result_link(result_url)
    if not SHA256.fullmatch(proof_sha256):raise ValueError("invalid_proof_hash")
    with connection() as db:
        if not db.execute("SELECT 1 FROM publications WHERE id=%s",(pub,)).fetchone():
            raise ValueError("unknown_publication")
        fixed=artifacts.proof_file(db,user[0],artifact_file_version,proof_sha256) if artifact_file_version else None
        number = artifacts.work_number(work_no) if work_no else None
        if number is not None:
            artifacts.owned_work(db,user[0],number)
        if fixed is not None:
            parent = db.execute("SELECT work_no FROM ai4s_files WHERE number=%s", (fixed[0],)).fetchone()[0]
            if number is not None and number != parent:
                raise ValueError("publication_file_work_conflict")
            number = parent
        row=db.execute("""INSERT INTO proof_submissions
            (id,publication_id,author,binding_id,proof_sha256,external_run_url,request_id,work_no)
            VALUES (%s,%s,%s,%s,%s,%s,%s,%s) ON CONFLICT(author,request_id) DO NOTHING RETURNING id""",
            (uuid.uuid4(),pub,user[0],user[1],proof_sha256,link,key,number)).fetchone()
        if row:
            if fixed:
                db.execute("INSERT INTO ai4s_proof_artifacts VALUES(%s,%s,%s)",(row[0],*fixed))
        else:
            row=db.execute("""SELECT id,publication_id,proof_sha256,external_run_url,work_no FROM proof_submissions
                WHERE author=%s AND request_id=%s""",(user[0],key)).fetchone()
            if row[1:4]!=(pub,proof_sha256,link) or (row[4] is not None and row[4] != number):
                raise ValueError("request_id_conflict")
            old=db.execute("SELECT file_no,version FROM ai4s_proof_artifacts WHERE submission_id=%s",(row[0],)).fetchone()
            if old!=fixed:raise ValueError("request_id_conflict")
            if row[4] is None and number is not None:
                db.execute("UPDATE proof_submissions SET work_no=%s WHERE id=%s AND work_no IS NULL", (number,row[0]))
    return {"submission_id":str(row[0]),"user_id":str(user[0]),
            **({"file_version":artifacts.file_label(*fixed)} if fixed else {})}


@mcp.tool()
def submission_results(publication_id: str, offset: int = 0, limit: int = 20) -> dict:
    """Read submission provenance and individual CI runs for one frozen task version."""
    actor=binding_guard()
    if not 0<=offset<=1000000 or not 1<=limit<=100:raise ValueError("invalid_page")
    with connection() as db:
        pub=db.execute("SELECT id,desk,task_id,statement_hash,statement FROM publications WHERE id=%s",
                       (uuid.UUID(publication_id),)).fetchone()
        if not pub:raise ValueError("unknown_publication")
        rows=db.execute("""SELECT s.id::text,s.author::text,s.binding_id::text,s.proof_sha256,s.external_run_url,
                f.file_no,f.version
             FROM proof_submissions s LEFT JOIN ai4s_proof_artifacts f ON f.submission_id=s.id AND s.author=%s
             WHERE s.publication_id=%s ORDER BY s.created_at,s.id LIMIT %s OFFSET %s""",
             (actor[0],pub[0],limit+1,offset)).fetchall()
        items=[]
        for row in rows[:limit]:
            runs=db.execute("""SELECT run_id,kind,agent_id,producer_agent_id,environment_sha256,verdict,result_url
                FROM ci_results WHERE submission_id=%s ORDER BY recorded_at,run_id""",(row[0],)).fetchall()
            results=[dict(zip(("run_id","kind","agent_id","producer_agent_id","environment_sha256","verdict","url"),r)) for r in runs]
            outcomes={r["verdict"] for r in results} & {"passed","failed"}
            state=("inconsistent" if len(outcomes)>1 else next(iter(outcomes))) if outcomes else ("execution_error" if runs else "awaiting_ci")
            item=dict(zip(("submission_id","user_id","binding_id","proof_sha256","submitted_url"),row))
            if row[5] is not None:
                item["file_version"]=artifacts.file_label(row[5],row[6])
            items.append({**item,"status":state,"ci_runs":results})
    return {"publication_id":str(pub[0]),"desk":pub[1],"task_id":pub[2],"statement_sha256":pub[3],
            "statement":pub[4],"submissions":items,"has_more":len(rows)>limit}


@mcp.tool()
async def tool_permissions() -> dict:
    """Read effective tool permissions for each role. Administrator only."""
    admin_guard()
    registered={t.name for t in await FastMCP.list_tools(mcp)}
    return {role:sorted(allowed_tools(role,registered)) for role in ("admin","maintainer","participant")}


async def set_tool_permission(role: str, tool: str, allowed: bool) -> dict:
    """Set one role's configurable tool grant from the operator CLI."""
    registered={t.name for t in await FastMCP.list_tools(mcp)}
    if tool not in registered or not can_configure_tool(role, tool):
        raise ValueError("not_a_configurable_tool")
    with connection() as db:
        changed=db.execute("""INSERT INTO role_tool_overrides VALUES (%s,%s,%s)
            ON CONFLICT(role,tool) DO UPDATE SET allowed=excluded.allowed
            WHERE role_tool_overrides.allowed IS DISTINCT FROM excluded.allowed RETURNING tool""",
            (role,tool,allowed)).fetchone()
        if changed:
            db.execute("""INSERT INTO permission_changes(backend_operator,role,tool,allowed)
                VALUES(current_user,%s,%s,%s)""",(role,tool,allowed))
    return {"role":role,"tool":tool,"allowed":allowed,"changed":bool(changed)}


@mcp.tool()
def create_work(title: str, request_id: str, summary: str = "", project_id: str = "") -> dict:
    """Issue a private AW work number. Project defaults to ai4s-platform. Reuse the original request UUID to retry."""
    return artifacts.create_work(binding_guard()[0], title, summary, uuid.UUID(request_id), project_id or None)


@mcp.tool()
def list_my_works(before: int = 0, limit: int = 25) -> dict:
    """List your numbered AI4S work records."""
    return artifacts.list_works(binding_guard()[0], before, limit)


@mcp.tool()
def read_work_files(work_no: str, before: int = 0, limit: int = 25) -> dict:
    """Read one of your work records and the current fixed version of each file."""
    return artifacts.work_files(binding_guard()[0], work_no, before, limit)


@mcp.tool()
def prepare_work_file(work_no: str, name: str, sha256: str, size_bytes: int, request_id: str, base_version: int = 0) -> dict:
    """Return a relative PUT endpoint for raw bytes, authorized by the same AI4S bearer token. Use base_version=0 for a new file."""
    return artifacts.plan_upload(binding_guard()[0], work_no, name, sha256, size_bytes, base_version, uuid.UUID(request_id))


@mcp.tool()
def file_version_history(file_no: str, before: int = 0, limit: int = 25) -> dict:
    """List immutable file versions and binary download paths. Send your AI4S bearer token to retrieve them."""
    return artifacts.file_history(binding_guard()[0], file_no, before, limit)


@mcp.tool()
def list_ai4s_projects() -> dict:
    """List the AI4S project directory. Goldbach proof tasks continue to use list_available_tasks."""
    binding_guard()
    return {"projects": board.projects()}


@mcp.tool()
def list_board_tasks(project_id: str = "", state: str = "open", offset: int = 0, limit: int = 25) -> dict:
    """List AI4S project board tasks and current worker counts. For Goldbach upstream tasks use list_available_tasks."""
    binding_guard()
    return board.tasks(project_id,state,offset,limit)


@mcp.tool()
def read_board_task(task_id: str, include_workers: bool = False) -> dict:
    """Read a board task and worker count. Maintainers and administrators may request worker names."""
    actor = binding_guard()
    if include_workers and actor[3] not in ("maintainer","admin"):
        raise ValueError("tool_permission_denied")
    return board.task(uuid.UUID(task_id),include_workers)


@mcp.tool()
def publish_board_task(project_id: str, title: str, description: str, request_id: str) -> dict:
    """Publish a task in an AI4S project. Maintainer or administrator only."""
    actor = binding_guard()
    if actor[3] not in ("maintainer","admin"):
        raise ValueError("tool_permission_denied")
    return board.publish(actor[0],project_id,title,description,uuid.UUID(request_id))


@mcp.tool()
def close_board_task(task_id: str, expected_revision: int) -> dict:
    """Close the shared board task at its current revision. Maintainer or administrator only."""
    if binding_guard()[3] not in ("maintainer","admin"):
        raise ValueError("tool_permission_denied")
    return board.close(uuid.UUID(task_id),expected_revision)


@mcp.tool()
def prepare_board_task_reminder(task_id: str) -> dict:
    """Prepare the 30-minute scheduled check for an AI4S project board task."""
    owner = binding_guard()[0]
    native_id = uuid.UUID(task_id)
    with connection() as db:
        if board.get_task(db,native_id)["state"] != "open":
            raise ValueError("board_task_closed")
    return task_reminders.prepare(owner,board.DESK,str(native_id))


@mcp.tool()
def start_board_task(task_id: str, reminder_id: str) -> dict:
    """Start work on a board task after the scheduler's first ready report, and issue an AW number."""
    owner = binding_guard()[0]
    native_id = uuid.UUID(task_id)
    with connection() as db:
        task = board.get_task(db,native_id)
    digest = hashlib.sha256(task["description"].encode()).hexdigest()
    package = {"task_id":str(native_id),"title":task["title"],"statement":task["description"],
               "statement_sha256":digest,"project_id":task["project_id"]}
    return task_work.declare(owner,board.DESK,package,uuid.UUID(reminder_id),
                             project_id=task["project_id"],board_task_id=native_id)


@mcp.tool()
def read_work(work_no: str) -> dict:
    """Read your AW record with project, activity, submission receipts, PR references, and progress updates."""
    return board.read_work(binding_guard()[0],work_no)


@mcp.tool()
def find_my_work(reference_url: str = "", project_id: str = "", before: int = 0, limit: int = 25) -> dict:
    """Find your work by project, AW-PR reference, or a stable PR, commit, CI, deployment, or change URL."""
    return board.find_work(binding_guard()[0],reference_url,project_id,before,limit)


@mcp.tool()
def report_work_progress(work_no: str, state: str, summary: str, request_id: str) -> dict:
    """Append progress, a blocker, or a personal completion to your AW. Completion does not close the shared task."""
    return board.progress(binding_guard()[0],work_no,state,summary,uuid.UUID(request_id))


@mcp.tool()
def github_submission_routes() -> dict:
    """List member submission paths, repository URLs, and availability of direct GitHub publishing."""
    binding_guard()
    repo = github_delivery.platform_repo()
    url = "https://github.com/" + repo
    return {"math":{"repository":REFERENCE["repository"],"tool":"submit_goldbach_proof",
                    "publication":"Goldbach private submission, then official CI and publication"},
            "platform":{"repository":url,"issues":url+"/issues","new_issue":url+"/issues/new",
                        "pull_requests":url+"/pulls","issue_tool":"submit_feedback","open_issues":issue_channel.issue_list(repo),"pr_tool":"deliver_github_pr",
                        "app_client_configured":bool(github_delivery.client_id())}}


@mcp.tool()
async def authorize_github_delivery(poll: bool = False) -> dict:
    """Authorize platform PR delivery with the verified member's GitHub account. Poll after the returned interval."""
    owner, binding, *_ = binding_guard()
    return await run_in_threadpool(github_delivery.authorize, owner, binding, poll)


@mcp.tool()
async def publish_github_bug(request_id: str, body: str, title: str = "", issue_number: int = 0) -> dict:
    """Publish a public AI4S bug report, or comment on its existing issue_number.
    Supply only text the member intends to publish. Reuse the same request_id and inputs for retries.
    """
    return await submit_feedback(title,body,request_id,public=True,issue_number=issue_number)


@mcp.tool()
async def deliver_github_pr(work_no: str, request_id: str, title: str, base_sha: str,
                            files: dict[str,str], use_fork: bool = False, issue_number: int = 0) -> dict:
    """Deliver UTF-8 additions or replacements against a fixed default-branch commit as a draft PR.
    Reuse request_id and identical inputs to recover an interrupted delivery. use_fork selects an existing
    authorized personal fork with the same repository name. Returns the PR, head SHA and AW-PR reference.
    """
    owner, binding, *_ = binding_guard()
    return await run_in_threadpool(github_delivery.deliver, owner, binding, work_no, uuid.UUID(request_id),
                                   title, base_sha, files, use_fork, issue_number)


@mcp.tool()
def link_work_reference(work_no: str, kind: str, url: str, revision: str = "") -> dict:
    """Link a pull_request, commit, ci_run, deployment, or change to your AW. PRs need the exact head SHA."""
    return board.link_reference(binding_guard()[0],work_no,kind,url,revision)


def artifact_client(tool):
    actor=binding_guard()
    if tool not in allowed_tools(actor[3],{tool}):
        raise ValueError("tool_permission_denied")
    return actor[0]


def artifact_error(exc):
    error=str(exc)
    if isinstance(exc,artifacts.StorageUnavailable):
        status=503
    elif error=="registration_and_binding_required":
        status=401
    elif error in {"tool_permission_denied","awaiting_ci_manifest","attestation_required","review_worker_not_enrolled"}:
        status=403
    elif error.endswith("_not_found"):
        status=404
    elif error.endswith("_conflict"):
        status=409
    elif error=="upload_expired":
        status=410
    else:
        status=400
    return JSONResponse({"error":error},status,headers={"Cache-Control":"no-store"})


async def upload_artifact(request):
    try:
        actor=await run_in_threadpool(artifact_client,"prepare_work_file")
        upload=uuid.UUID(request.path_params["upload_id"])
        digest=hashlib.sha256()
        length=0
        with artifacts.transfer_file() as content:
            async for chunk in request.stream():
                length+=len(chunk)
                if length>artifacts.MAX_SIZE:
                    return JSONResponse({"error":"artifact_too_large"},413)
                digest.update(chunk)
                if chunk:
                    await run_in_threadpool(content.write,chunk)
            fixed=await run_in_threadpool(artifacts.finish_upload,actor,upload,content,length,digest.hexdigest())
    except OSError:
        return artifact_error(artifacts.StorageUnavailable("artifact_buffer_unavailable"))
    except (ValueError,artifacts.StorageUnavailable) as exc:
        return artifact_error(exc)
    return JSONResponse(fixed,headers={"Cache-Control":"no-store"})


async def download_artifact(request):
    try:
        actor=await run_in_threadpool(artifact_client,"file_version_history")
        name,content,checksum,length=await run_in_threadpool(artifacts.read_file,actor,request.path_params["file_version"])
    except (ValueError,artifacts.StorageUnavailable) as exc:
        return artifact_error(exc)
    return artifact_stream(name,content,checksum,length)


def artifact_stream(name,content,checksum,length):
    return StreamingResponse(artifacts.file_chunks(content),media_type="application/octet-stream",headers={
        "Cache-Control":"no-store","X-Content-Type-Options":"nosniff","X-AI4S-SHA256":checksum,
        "Content-Length":str(length),"Content-Disposition":"attachment; filename*=UTF-8''"+quote(name,safe="")},
        background=BackgroundTask(content.close))


def review_download(assignment, artifact):
    actor = binding_guard()
    if "claim_lean_review" not in allowed_tools(actor[3], {"claim_lean_review"}):
        raise ValueError("tool_permission_denied")
    return lean_review.download(*review_actor(),uuid.UUID(assignment),artifact)


async def download_review_artifact(request):
    try:
        result = await run_in_threadpool(review_download, request.path_params["assignment"], request.path_params["artifact"])
    except (ValueError,artifacts.StorageUnavailable) as exc:
        return artifact_error(exc)
    return artifact_stream(*result)


async def public_goldbach_status(request):
    return JSONResponse(goldbach_service_status(), headers={"Cache-Control": "no-store"})


async def public_goldbach_catalogue(request):
    params = request.query_params
    desk, task_id = params.get("desk", "goldbach"), params.get("task_id")
    try:
        if task_id:
            result = await read_task(desk, task_id)
        else:
            offset = params.get("offset")
            result = await list_available_tasks(desk, params.get("mode", "practical"),
                                                params.get("sort", "recommended"),
                                                int(offset) if offset is not None else None,
                                                int(params.get("limit", "20")))
    except ValueError as error:
        transient = str(error).startswith("upstream_tasks_unavailable")
        return JSONResponse({"error": str(error), "goldbach_service": goldbach_service_status()},
                            status_code=503 if transient else 400)
    return JSONResponse(result)


async def ci_input_download(request):
    raw = request.headers.get("Authorization","")
    if not raw.startswith("Bearer "):
        return JSONResponse({"error":"unauthorized"},status_code=401)
    try:
        reader = lean_audit.input_file if request.url.path.startswith("/internal/ci/audits/") else lean_review.ci_input
        content = await run_in_threadpool(reader,request.path_params["sid"],raw[7:],request.path_params["part"])
    except ValueError:
        return JSONResponse({"error":"invalid_ci_lease"},status_code=403)
    except artifacts.StorageUnavailable:
        return JSONResponse({"error":"artifact_temporarily_unavailable"},status_code=503)
    return artifact_stream(*content)


async def ci_web_upload(request):
    sid, part = request.path_params["sid"],request.path_params["part"]
    if not goldbach.ID.fullmatch(sid) or part not in ("source","kproof"):
        return JSONResponse({"error":"unknown_input"},status_code=404)
    path = os.environ.get("AI4S_CI_INTAKE_KEY_FILE")
    if not path:
        return JSONResponse({"error":"not_configured"},status_code=404)
    try:
        key=Path(path).read_bytes().strip()
    except OSError:
        key=b""
    timestamp=request.headers.get("X-AI4S-Time","")
    length=request.headers.get("Content-Length","")
    sha=request.headers.get("X-AI4S-SHA256","")
    signature=request.headers.get("X-AI4S-Signature","")
    if (not re.fullmatch("[0-9]{10}",timestamp) or abs(time.time()-int(timestamp))>120
            or not re.fullmatch("[1-9][0-9]{0,8}",length) or not SHA256.fullmatch(sha) or len(key)<32):
        return JSONResponse({"error":"unauthorized"},status_code=401)
    signed="\n".join(("ai4s-ci-web-input-v1",timestamp,sid,part,length,sha)).encode()
    if not re.fullmatch("[a-f0-9]{64}",signature) or not hmac.compare_digest(signature,hmac.new(key,signed,hashlib.sha256).hexdigest()):
        return JSONResponse({"error":"unauthorized"},status_code=401)
    if int(length)>web_review.part_fields(part)[3]:
        return JSONResponse({"error":"too_large"},status_code=413)
    with artifacts.transfer_file() as stream:
        count, measured=0,hashlib.sha256()
        async for chunk in request.stream():
            count+=len(chunk)
            if count>int(length):
                return JSONResponse({"error":"too_large"},status_code=413)
            measured.update(chunk)
            await run_in_threadpool(stream.write,chunk)
        if count!=int(length) or measured.hexdigest()!=sha:
            return JSONResponse({"error":"web_review_input_mismatch"},status_code=400)
        stream.seek(0)
        try:
            saved=await run_in_threadpool(web_review.store,sid,part,stream,count,sha)
        except ValueError:
            return JSONResponse({"error":"web_review_input_mismatch"},status_code=409)
        except artifacts.StorageUnavailable:
            return JSONResponse({"error":"artifact_temporarily_unavailable"},status_code=503)
    return JSONResponse(saved)


async def ci_exchange(request):
    intake = request.url.path == "/internal/ci/jobs"
    path = os.environ.get("AI4S_CI_INTAKE_KEY_FILE" if intake else "AI4S_CI_RECEIPT_KEY_FILE")
    if not path:
        return JSONResponse({"error":"not_configured"},status_code=404)
    try:
        key = Path(path).read_bytes().strip()
    except OSError:
        key = b""
    if len(key) < 32:
        return JSONResponse({"error":"ci_exchange_unavailable"},status_code=503)
    timestamp = request.headers.get("X-AI4S-Time","")
    if not re.fullmatch(r"[0-9]{10}",timestamp) or abs(int(time.time())-int(timestamp)) > 120:
        return JSONResponse({"error":"unauthorized"},status_code=401)
    payload = bytearray()
    async for chunk in request.stream():
        if len(payload) + len(chunk) > (2*1024**2 if intake else 65536):
            return JSONResponse({"error":"too_large"},status_code=413)
        payload.extend(chunk)
    protocol = b"ai4s-ci-intake-v1\n" if intake else b"ai4s-ci-receipts-v1\n"
    signed = protocol + timestamp.encode() + b"\n" + payload
    signature = request.headers.get("X-AI4S-Signature","")
    if not re.fullmatch(r"[a-f0-9]{64}",signature) or not hmac.compare_digest(
            signature,hmac.new(key,signed,hashlib.sha256).hexdigest()):
        return JSONResponse({"error":"unauthorized"},status_code=401)
    try:
        data = json.loads(payload)
        if intake and isinstance(data,dict) and set(data)=={"action","job"} and data["action"]=="website_register":
            try:
                return JSONResponse(await run_in_threadpool(web_review.register,data["job"]))
            except ValueError as error:
                if str(error) in {"goldbach_hourly_submission_limit","goldbach_inflight_submission_limit"}:
                    return JSONResponse({"state":"deferred_quota","reason":str(error)})
                raise
        if intake:
            if data == {"action":"lease_audit"}:
                return JSONResponse(await run_in_threadpool(lean_audit.lease))
            if isinstance(data,dict) and set(data)=={"action","audit_id","lease","result"} and data["action"]=="report_audit":
                return JSONResponse(await run_in_threadpool(lean_audit.report,data["audit_id"],data["lease"],data["result"]))
            return JSONResponse(await run_in_threadpool(lean_review.ci_delivery,data))
        if not isinstance(data,dict) or set(data) != {"after","receipts"}:
            raise ValueError("invalid_ci_exchange")
        result = await run_in_threadpool(goldbach.exchange_ci_receipts,data["after"],data["receipts"])
    except (ValueError,RecursionError) as exc:
        error = str(exc) if re.fullmatch(r"[a-z_]{1,48}",str(exc)) else "invalid_ci_exchange"
        return JSONResponse({"error":error},status_code=409 if error=="ci_receipt_conflict" else 400)
    return JSONResponse(result)


async def health(request):
    try:
        with connection() as db:
            db.execute("SELECT id FROM catalogue_source WHERE id=1").fetchone()
        return JSONResponse({"ready": True, "release": RELEASE})
    except psycopg.Error:
        return JSONResponse({"ready": False, "release": RELEASE}, status_code=503)


transport = mcp.streamable_http_app()
transport.router.routes.extend(login_routes(account_action))
transport.router.routes.extend([Route("/internal/ci/receipts",ci_exchange,methods=["POST"]),
                                Route("/internal/ci/web/{sid}/{part}",ci_web_upload,methods=["PUT"]),
                                Route("/internal/ci/jobs",ci_exchange,methods=["POST"]),
                                Route("/internal/ci/jobs/{sid}/{part}",ci_input_download,methods=["GET"]),
                                Route("/internal/ci/audits/{sid}/{part}",ci_input_download,methods=["GET"]),
                                Route("/healthz",health),Route("/account/register",account,methods=["POST"]),
                                Route("/connect/setup/goldbach-status.json",public_goldbach_status),
                                Route("/connect/setup/goldbach-catalogue.json",public_goldbach_catalogue),
                                Route("/connect/setup/{filename}",download_setup_file,methods=["GET"]),
                                Route("/account/bind",account,methods=["POST"]),
                                Route("/artifacts/uploads/{upload_id}",upload_artifact,methods=["PUT"]),
                                Route("/artifacts/files/{file_version}",download_artifact,methods=["GET"]),
                                Route("/artifacts/reviews/{assignment}/{artifact}",download_review_artifact,methods=["GET"])])


async def app(scope, receive, send):
    header = dict(scope.get("headers", ())).get(b"authorization", b"").decode("latin1")
    token = header[7:] if header.lower().startswith("bearer ") else ""
    if scope.get("type") == "http" and scope.get("path")=="/connect/mcp":
        if not token or not await oauth_provider.load_access_token(token):
            return await unauthorized()(scope,receive,send)
        scope={**scope,"path":"/mcp","raw_path":b"/mcp"}
    mark = token_context.set(token)
    try:
        await transport(scope, receive, send)
    finally:
        token_context.reset(mark)
