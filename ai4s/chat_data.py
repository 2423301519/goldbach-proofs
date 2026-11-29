"""Read selected group messages from an operator-configured Chat Data endpoint."""

import json
import os
import re
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlsplit

import httpx

MAX_RESPONSE = 2 * 1024 * 1024
MAX_LIMIT = 100
GROUP_ID = re.compile(r"[A-Za-z0-9_.:@+-]{1,200}")
BEARER = re.compile(r"[A-Za-z0-9_.~+/=-]{12,4096}")


@dataclass(frozen=True)
class Settings:
    base_url: str
    token: str = field(repr=False)
    allowed_group_ids: frozenset[str]


def settings():
    path = Path(os.environ.get("AI4S_LIVE_CHAT_SETTINGS", "/run/ai4s-chat-data/settings.json"))
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        raise ValueError("live_chat_not_configured") from None
    except (OSError, ValueError):
        raise ValueError("live_chat_invalid_configuration") from None

    try:
        url = raw["base_url"].rstrip("/")
        origin = urlsplit(url)
        token = raw["bearer_token"]
        groups = raw["allowed_group_ids"]
        if (origin.scheme != "https" or not origin.hostname or origin.username is not None
                or origin.password is not None or origin.query or origin.fragment
                or not origin.path.endswith("/chat-data") or any(char.isspace() for char in url)
                or not BEARER.fullmatch(token) or not isinstance(groups, list)
                or not groups or not all(isinstance(g, str) and GROUP_ID.fullmatch(g) for g in groups)):
            raise ValueError
        return Settings(url, token, frozenset(groups))
    except (KeyError, TypeError, AttributeError, ValueError):
        raise ValueError("live_chat_invalid_configuration") from None


async def get_json(config, endpoint, params=None):
    headers = {"Authorization": f"Bearer {config.token}", "Accept": "application/json"}
    try:
        async with httpx.AsyncClient(base_url=config.base_url + "/", headers=headers,
                                     follow_redirects=False, trust_env=False, timeout=8) as client:
            async with client.stream("GET", endpoint, params=params) as response:
                if response.status_code in (401, 403):
                    raise ValueError("live_chat_upstream_access_denied")
                if response.status_code != 200:
                    raise ValueError("live_chat_source_unavailable")
                body = bytearray()
                async for chunk in response.aiter_bytes():
                    body.extend(chunk)
                    if len(body) > MAX_RESPONSE:
                        raise ValueError("live_chat_response_too_large")
    except httpx.HTTPError:
        raise ValueError("live_chat_source_unavailable") from None
    try:
        result = json.loads(body)
        if not isinstance(result, dict):
            raise ValueError
        return result
    except (ValueError, UnicodeError):
        raise ValueError("live_chat_invalid_response") from None


def integer(value, *, optional=False):
    if value is None and optional:
        return None
    if type(value) is not int or not 0 <= value < 2**63:
        raise ValueError("live_chat_invalid_response")
    return value


def timestamp(value):
    if value is None:
        return None
    try:
        return datetime.fromtimestamp(integer(value), timezone.utc).isoformat()
    except (OSError, OverflowError, ValueError):
        raise ValueError("live_chat_invalid_response") from None


async def list_groups():
    config = settings()
    group_page = await get_json(config, "v1/groups")
    groups = group_page.get("groups")
    if not isinstance(groups, list):
        raise ValueError("live_chat_invalid_response")
    allowed = {}
    for row in groups:
        if not isinstance(row, dict) or not isinstance(row.get("id"), str):
            raise ValueError("live_chat_invalid_response")
        group_id = row["id"]
        if group_id not in config.allowed_group_ids:
            continue
        if group_id in allowed or not isinstance(row.get("name"), str):
            raise ValueError("live_chat_invalid_response")
        allowed[group_id] = {"group_id": group_id, "name": row["name"][:300],
            "message_count": integer(row.get("message_count"), optional=True),
            "latest_at": timestamp(row.get("latest"))}
    return {"source": "group_chat_data", "groups": list(allowed.values()),
            "checked_at": datetime.now(timezone.utc).isoformat()}


def describe_message(row, group_id):
    if (not isinstance(row, dict) or row.get("group_id") != group_id
            or not isinstance(row.get("sender"), str) or not isinstance(row.get("record_id"), str)
            or type(row.get("type")) is not int):
        raise ValueError("live_chat_invalid_response")
    is_text = row["type"] == 1
    body = row.get("body") if is_text else None
    if is_text and not isinstance(body, str):
        raise ValueError("live_chat_invalid_response")
    return {"seq": integer(row.get("seq")), "record_id": row["record_id"][:300], "sent_at": timestamp(row.get("timestamp")),
            "sender": row["sender"][:300], "type": row["type"], "kind": "text" if is_text else "non_text",
            "text": body[:4000] if body is not None else None, "text_truncated": body is not None and len(body) > 4000}


async def read_group(group_id, before, after, limit):
    if (not GROUP_ID.fullmatch(group_id) or not 1 <= limit <= MAX_LIMIT
            or not 0 <= before < 2**63 or not 0 <= after < 2**63 or (before and after)):
        raise ValueError("invalid_live_chat_page")
    config = settings()
    if group_id not in config.allowed_group_ids:
        raise ValueError("live_chat_group_not_available")
    params = {"group_id": group_id, "limit": limit}
    if before:
        params["before"] = before
    if after:
        params["after"] = after
    page = await get_json(config, "v1/messages", params)
    rows, more = page.get("messages"), page.get("has_more")
    ordering = page.get("ordering")
    if not isinstance(rows, list) or len(rows) > limit or type(more) is not bool or not isinstance(ordering, str):
        raise ValueError("live_chat_invalid_response")
    cursor = integer(page.get("next_cursor"), optional=True)
    if more and cursor is None:
        raise ValueError("live_chat_invalid_response")
    return {"source": "group_chat_data", "group_id": group_id,
            "messages": [describe_message(row, group_id) for row in rows],
            "has_more": more, "next_cursor": cursor, "ordering": ordering[:120],
            "latest_cursor": integer(page.get("latest_cursor"), optional=True),
            "checked_at": datetime.now(timezone.utc).isoformat()}
