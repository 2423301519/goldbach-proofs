#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["mcp==1.30.0"]
# ///
"""Local MCP transport for native AI4S account tools and the public AI4S MCP."""

import asyncio
import base64
import errno
import hashlib
import json
import os
import re
import secrets
import shutil
import stat
import tempfile
import time
from contextlib import asynccontextmanager, suppress
from pathlib import Path
from urllib.parse import parse_qs, urljoin, urlsplit

import httpx
from mcp import ClientSession, types
from mcp.client.streamable_http import streamable_http_client
from mcp.server.lowlevel import NotificationOptions, Server
from mcp.server.stdio import stdio_server


WINDOWS = os.name == "nt"
if WINDOWS:
    import msvcrt
else:
    import fcntl


ORIGIN = "https://ai4s.dwknowledge.cloud"
RESOURCE = ORIGIN + "/connect/mcp"
CALLBACK = "http://127.0.0.1:49152/ai4s-callback"
STORAGE = Path.home() / ".ai4s-mcp"
if WINDOWS and os.environ.get("LOCALAPPDATA"):
    STORAGE = Path(os.environ["LOCALAPPDATA"]) / "AI4S-MCP"
REGISTRATION_MIN_PASSWORD_LENGTH = 6
SIGN_IN_PROMPT = (
    "已有 AI4S 账号的话，请提供账号名和原密码。第一次使用、还没有账号的话，"
    f"请选一个账号名，并设一个至少 {REGISTRATION_MIN_PASSWORD_LENGTH} 个字符的新密码。"
    "我会在这里帮你注册并登录。"
)
SIGN_IN_GUIDANCE = (
    "Handle AI4S sign-in and registration entirely in the current chat with ai4s_sign_in. "
    "Call it only after the user asks or agrees, and ask only for missing AI4S credentials. "
    "Before requesting account information, explain both choices in the same message: "
    "existing users enter their original password; first-time users choose a username and make up a new password. "
    "If the user does not know a password, offer the first-time sign-up option if they do not already have an account. "
    "Use mode auto by default when the user asks to sign in: sign into the existing account, or "
    "create and sign into an ordinary account if the username is unused. Use mode login if the user "
    "asks for login only. If an existing account rejects its password, ask the user to check it. "
    f"New accounts require at least {REGISTRATION_MIN_PASSWORD_LENGTH} password characters. "
    "Do not direct the user to a terminal, command line, PowerShell, or web page for AI4S sign-in. "
    "Never use shell commands for sign-in or repeat credentials."
)
GITHUB_LINK_GUIDANCE = (
    "For Goldbach GitHub identity linking or renewal, prefer ai4s_link_github after the member "
    "agrees to create a one-time secret Gist using their existing local GitHub CLI login. "
    "Use the returned state to guide the next step. Use the manual Gist workflow when the "
    "local tool is unavailable or when the member chooses the offered fallback. Keep the Gist link and challenge contents "
    "out of user-facing summaries. The AI4S sign-in process is separate."
)
GITHUB_HANDLE = re.compile(r"[a-zA-Z0-9]+(?:-[a-zA-Z0-9]+)*", re.ASCII)
GIST_ID = re.compile(r"[0-9a-f]{32}", re.ASCII)
AUTH_TOOL = types.Tool(
    name="ai4s_sign_in",
    description=SIGN_IN_GUIDANCE,
    inputSchema={
        "type": "object",
        "properties": {
            "username": {"type": "string", "minLength": 3, "maxLength": 48},
            "password": {"type": "string", "minLength": 1, "maxLength": 256, "format": "password",
                         "description": f"Existing accounts use their original password. First-time users choose a new password of at least {REGISTRATION_MIN_PASSWORD_LENGTH} characters."},
            "mode": {"type": "string", "enum": ["auto", "login", "register"], "default": "auto"},
        },
        "required": ["username", "password"],
        "additionalProperties": False,
    },
)
STATUS_TOOL = types.Tool(
    name="ai4s_auth_status",
    description="Check the local AI4S connection and current identity. When signed out, use sign_in_prompt to explain both login and first-time registration before requesting credentials.",
    inputSchema={"type": "object", "additionalProperties": False},
)
LOCAL_LEASE_TOOL = types.Tool(
    name="resume_local_goldbach_claim",
    description="Resume the member's existing unsubmitted main-site lease from the official local lease store. Keep the bearer inside this tool.",
    inputSchema={"type":"object","properties":{"desk":{"type":"string"},"task_id":{"type":"string"},
                 "kind":{"enum":["prove","refute"],"default":"prove"}},"required":["desk","task_id"],"additionalProperties":False},
)
PROOF_REPO = "CGandGameEngineLearner/goldbach-proofs"
TASK_ID = re.compile(r"L-[a-z0-9]+(?:-[a-z0-9]+)*")
REVIEW_TAG = re.compile(r"^\[agent-review(?:\|[^\]\r\n]+)?\](?:\s+|$)")
PEER_TOOLS = [
    types.Tool(
        name="goldbach_task_discussion",
        description="Look up the original GitHub Discussion for a task. Use body and confirmed=true only after the member explicitly agrees to publish that text.",
        inputSchema={"type":"object","properties":{"desk":{"type":"string"},"task_id":{"type":"string"},
            "body":{"type":"string","maxLength":4000},"discussion_number":{"type":"integer","minimum":1},
            "confirmed":{"type":"boolean"}},"required":["desk","task_id"],"additionalProperties":False},
    ),
    types.Tool(
        name="list_goldbach_peer_reviews",
        description="Read original Goldbach peer reviews for a published proof or a pull request.",
        inputSchema={"type":"object","properties":{"desk":{"type":"string"},"target":{"type":"string"},
            "limit":{"type":"integer","minimum":1,"maximum":50}},"required":["target"],"additionalProperties":False},
    ),
    types.Tool(
        name="post_goldbach_peer_review",
        description="Post a public agent review on the official proof commit or PR. Get the member's consent for the exact text and destination.",
        inputSchema={"type":"object","properties":{"desk":{"type":"string"},"target":{"type":"string"},
            "body":{"type":"string","maxLength":50},"model":{"type":"string"},"harness":{"type":"string"},
            "confirmed":{"type":"boolean"}},"required":["target","body","confirmed"],"additionalProperties":False},
    ),
]
PEER_TOOL_NAMES = {tool.name for tool in PEER_TOOLS}
GITHUB_LINK_TOOL = types.Tool(
    name="ai4s_link_github",
    description=GITHUB_LINK_GUIDANCE + " Reuse the installed gh login, create the verification files and finish binding. "
                "If binding is already verified, return the existing account.",
    inputSchema={"type": "object", "properties": {
        "confirmed": {"type": "boolean", "const": True,
                      "description": "True only after the user agrees to link via a one-time GitHub secret Gist."},
        "github_handle": {"type": "string", "maxLength": 39,
                          "description": "Optional expected GitHub username, checked against the local gh login."},
    }, "required": ["confirmed"], "additionalProperties": False},
)
SKILL_TOOL = types.Tool(
    name="get_ai4s_skill",
    description="Read the official AI4S workflow Skill, including the 30-minute status reminder.",
    inputSchema={"type": "object", "additionalProperties": False},
)
SKILL_PATH = "/connect/setup/ai4s-task-workflow.SKILL.md"
PROMPT_PATH = "/connect/setup/AI4S-SYSTEM-PROMPT.md"
PROMPT_URI = "ai4s://presets/system-prompt"
PROMPT_TOOL = types.Tool(
    name="get_ai4s_system_prompt",
    description="Read the official AI4S system prompt for work, task, and connection reporting.",
    inputSchema={"type":"object","additionalProperties":False},
)

PUBLIC_TOOLS = [
    types.Tool(name="goldbach_service_status", description="Check Goldbach maintenance notices before sign-in.",
               inputSchema={"type":"object","additionalProperties":False}),
    types.Tool(name="list_available_tasks", description="Browse available Goldbach tasks before sign-in.",
               inputSchema={"type":"object","additionalProperties":False,"properties":{
                   "desk":{"type":"string"}, "mode":{"type":"string","enum":["practical","all"]},
                   "sort":{"type":"string","enum":["recommended","random","points_desc","points_asc"]},
                   "offset":{"type":"integer","minimum":0}, "limit":{"type":"integer","minimum":1,"maximum":50},
               }}),
    types.Tool(name="read_task", description="Read one public Goldbach task before sign-in.",
               inputSchema={"type":"object","additionalProperties":False,"required":["task_id"],
                            "properties":{"desk":{"type":"string"}, "task_id":{"type":"string","minLength":1}}}),
]


server = Server("AI4S", instructions=(
    "Read get_ai4s_system_prompt and get_ai4s_skill, then call ai4s_auth_status. "
    "Report the actual work number, task status, and AI4S or Hub connection when relevant. "
    + SIGN_IN_GUIDANCE
    + " If this tool is unavailable, explain that AI4S local MCP must be enabled before asking for "
    "credentials. After successful sign-in, call ai4s_auth_status to check the account. "
    "Proof authors can work in their own environment. Require a container check and an environment "
    "receipt only when the user will perform independent reviews. Reviewers should call get_environment_setup."
    + "\n\n" + GITHUB_LINK_GUIDANCE
))
github_link_lock = asyncio.Lock()


class LoginError(Exception):
    pass


def http_client(*, timeout=15, **kwargs):
    return httpx.AsyncClient(base_url=ORIGIN, trust_env=False, timeout=timeout, **kwargs)


def token_record(response, client_id):
    if response.status_code != 200:
        raise LoginError(f"AI4S 凭证交换失败（HTTP {response.status_code}）。")
    payload = response.json()
    return {
        "client_id": client_id,
        "access_token": payload["access_token"],
        "refresh_token": payload["refresh_token"],
        "expires_at": int(time.time()) + payload["expires_in"],
    }


async def sign_in(username, password, mode):
    if (
        not isinstance(username, str)
        or not re.fullmatch(r"[A-Za-z0-9_.-]{3,48}", username)
        or not isinstance(password, str)
        or not 1 <= len(password) <= 256
        or mode not in ("auto", "login", "register")
    ):
        raise LoginError("请检查账号格式、密码及登录方式。")
    verifier = secrets.token_urlsafe(48)
    challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
    state = secrets.token_urlsafe(24)
    async with http_client(follow_redirects=False) as client:
        registration = await client.post("/register", json={
            "client_name": "AI4S MCP", "redirect_uris": [CALLBACK],
            "token_endpoint_auth_method": "none", "grant_types": ["authorization_code", "refresh_token"],
            "response_types": ["code"],
        })
        if registration.status_code != 201:
            raise LoginError(f"AI4S 客户端登记失败（HTTP {registration.status_code}）。")
        client_id = registration.json()["client_id"]
        auth = await client.get("/authorize", params={
            "client_id": client_id, "redirect_uri": CALLBACK, "response_type": "code",
            "scope": "math", "state": state, "code_challenge": challenge,
            "code_challenge_method": "S256", "resource": RESOURCE,
        })
        flow_url = urlsplit(urljoin(ORIGIN, auth.headers.get("location", "")))
        flow = parse_qs(flow_url.query).get("flow", [])
        if (auth.status_code != 302 or (flow_url.scheme, flow_url.netloc) != (urlsplit(ORIGIN).scheme, urlsplit(ORIGIN).netloc)
                or flow_url.path != "/account/authorize" or len(flow) != 1):
            raise LoginError("AI4S 没有返回有效的授权会话。")
        actions = {"auto": ("bind", "register"), "login": ("bind",), "register": ("register",)}
        for action in actions[mode]:
            if action == "register" and len(password) < REGISTRATION_MIN_PASSWORD_LENGTH:
                message = f"新账号密码至少需要 {REGISTRATION_MIN_PASSWORD_LENGTH} 个字符。"
                if mode == "auto":
                    message = "登录失败。已有账号请核对原密码。" + message
                raise LoginError(message)
            consent = await client.post("/account/authorize", headers={"Origin": ORIGIN}, json={
                "flow": flow[0], "code_verifier": verifier, "action": action,
                "username": username, "secret": password,
            })
            if consent.headers.get("content-type", "").split(";", 1)[0] != "application/json":
                raise LoginError(f"AI4S 未返回有效的对话登录响应（HTTP {consent.status_code}）。")
            result = consent.json()
            if consent.status_code == 200:
                break
            if consent.status_code == 401 and result.get("error") == "invalid_credentials":
                continue
            if consent.status_code == 409 and result.get("error") == "username_unavailable":
                raise LoginError("此账号名已注册。请核对原密码。")
            raise LoginError(f"AI4S 未接受登录请求（HTTP {consent.status_code}）。")
        else:
            raise LoginError("AI4S 登录失败。请核对账号和原密码。")
        callback = urlsplit(result.get("redirect_uri", ""))
        query = parse_qs(callback.query)
        if (callback._replace(query="").geturl() != CALLBACK or query.get("state") != [state]
                or len(query.get("code", [])) != 1):
            raise LoginError("AI4S 返回的授权结果无法核对。")
        exchange = await client.post("/token", data={
            "grant_type": "authorization_code", "client_id": client_id, "redirect_uri": CALLBACK,
            "code": query["code"][0], "code_verifier": verifier, "resource": RESOURCE,
        })
        return token_record(exchange, client_id), action


def is_windows_reparse_point(path):
    try:
        attributes = path.lstat().st_file_attributes
    except FileNotFoundError:
        return False
    return bool(attributes & stat.FILE_ATTRIBUTE_REPARSE_POINT)


@asynccontextmanager
async def credential_lock():
    STORAGE.mkdir(mode=0o700, exist_ok=True)
    lock_path = STORAGE / "oauth.lock"
    flags = os.O_CREAT | os.O_RDWR
    if WINDOWS:
        if is_windows_reparse_point(STORAGE) or is_windows_reparse_point(lock_path):
            raise LoginError("AI4S 本地凭据目录和锁文件不能是链接或重解析点。")
        lock_busy = (errno.EACCES,)
    else:
        storage_info = STORAGE.lstat()
        if (stat.S_ISLNK(storage_info.st_mode) or storage_info.st_uid != os.getuid()
                or storage_info.st_mode & 0o077):
            raise LoginError("AI4S 本地凭据目录必须归当前用户所有，且仅当前用户可访问。")
        flags |= os.O_NOFOLLOW
        lock_busy = (errno.EAGAIN, errno.EWOULDBLOCK)
    fd = os.open(lock_path, flags, 0o600)
    try:
        deadline = time.monotonic() + 20
        while True:
            try:
                if WINDOWS:
                    msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
                else:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except OSError as error:
                if error.errno not in lock_busy:
                    raise
                if time.monotonic() >= deadline:
                    raise LoginError("另一个 AI4S 客户端正在更新授权，请稍后重试。") from None
                await asyncio.sleep(0.1)
        try:
            yield
        finally:
            if WINDOWS:
                msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
    finally:
        os.close(fd)


def save_credentials(record):
    tmp = tempfile.NamedTemporaryFile(mode="w", dir=STORAGE, delete=False)
    path = Path(tmp.name)
    try:
        with tmp:
            json.dump(record, tmp)
        path.replace(STORAGE / "oauth.json")
    finally:
        path.unlink(missing_ok=True)


async def access_token():
    async with credential_lock():
        path = STORAGE / "oauth.json"
        if WINDOWS and is_windows_reparse_point(path):
            raise LoginError("AI4S 本地凭据文件不能是链接或重解析点。")
        if not path.exists():
            return None
        with path.open() as file:
            record = json.load(file)
        if record["expires_at"] > time.time() + 60:
            return record["access_token"]
        async with http_client() as client:
            response = await client.post("/token", data={
                "grant_type": "refresh_token", "client_id": record["client_id"],
                "refresh_token": record["refresh_token"], "resource": RESOURCE,
            })
        if response.status_code in (400, 401) and response.json().get("error") in ("invalid_grant", "invalid_client"):
            return None
        record = token_record(response, record["client_id"])
        save_credentials(record)
        return record["access_token"]


@asynccontextmanager
async def upstream(token, *, timeout=15):
    async with http_client(headers={"Authorization": f"Bearer {token}"}, timeout=timeout) as client:
        async with streamable_http_client(RESOURCE, http_client=client) as (reader, writer, _):
            async with ClientSession(reader, writer) as session:
                await session.initialize()
                yield session


def valid_github_handle(value):
    return isinstance(value, str) and len(value) <= 39 and GITHUB_HANDLE.fullmatch(value) is not None


def tool_object(result):
    data = result.structuredContent or json.loads(result.content[0].text)
    return data.get("result", data)


async def gh_api(executable, *arguments, payload=None):
    env = os.environ.copy()
    for name in ("GH_TOKEN", "GITHUB_TOKEN", "GH_DEBUG"):
        env.pop(name, None)
    env["GH_PROMPT_DISABLED"] = "1"
    process = await asyncio.create_subprocess_exec(
        executable, "api", "--hostname", "github.com", *arguments,
        stdin=asyncio.subprocess.PIPE if payload is not None else asyncio.subprocess.DEVNULL,
        stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.DEVNULL, env=env, cwd=Path.home(),
    )
    try:
        stdout, _ = await asyncio.wait_for(process.communicate(payload), timeout=12)
    except (TimeoutError, asyncio.CancelledError):
        with suppress(ProcessLookupError):
            process.kill()
        await process.wait()
        raise
    return stdout.decode("utf-8").strip() if process.returncode == 0 else None


async def github_json(executable, endpoint, *, write=None, paginate=False):
    args = ["--paginate", "--slurp"] if paginate else []
    if write is not None:
        args.extend(("--method", "POST", "--input", "-"))
    output = await gh_api(executable, endpoint, *args,
                          payload=json.dumps(write).encode() if write is not None else None)
    if output is None:
        action = "写入结果待确认，请先刷新目标页面再重试。" if write is not None else "读取失败，请检查 GitHub CLI 登录和仓库权限。"
        raise LoginError("GitHub " + action)
    data = json.loads(output)
    if isinstance(data, dict) and data.get("errors"):
        raise LoginError("GitHub 返回错误，请检查目标和权限。")
    return [item for page in data for item in page] if paginate else data


async def checked_github_actor(session, executable):
    status = await session.call_tool("onboarding_status", {})
    if status.isError:
        raise LoginError("无法确认 AI4S 会话的 GitHub 身份。")
    identity = tool_object(status)
    github = identity.get("goldbach") or {}
    actor = await github_json(executable, "user")
    if not identity.get("github_verified_for_binding") or actor.get("id") != github.get("github_uid"):
        raise LoginError("本机 gh 账号须与当前 AI4S 会话验证过的 GitHub 账号一致。")
    return actor["login"]


async def proof_task(session, desk, task_id):
    if len(task_id)>200 or not TASK_ID.fullmatch(task_id):
        raise LoginError("请使用原题号。")
    response = await session.call_tool("read_task", {"desk":desk,"task_id":task_id})
    if response.isError:
        raise LoginError("无法读取对应题库的原题。")
    task = tool_object(response)
    if task.get("task_id") != task_id or not task.get("statement"):
        raise LoginError("无法确认原题。")
    return task


async def task_discussion(session, executable, arguments):
    from urllib.parse import urlencode
    desk, task_id = arguments["desk"], arguments["task_id"]
    await proof_task(session, desk, task_id)
    query = f'repo:{PROOF_REPO} in:title "{task_id}"'
    search_url = "https://github.com/search?" + urlencode({"q":query,"type":"discussions"})
    if not executable and "body" not in arguments:
        return {"state":"open_on_github","url":search_url}
    if "body" in arguments:
        body = arguments["body"]
        if arguments.get("confirmed") is not True or not isinstance(body,str) or not 1<=len(body.strip())<=4000:
            raise LoginError("发布讨论前请让成员确认正文。")
        login = await checked_github_actor(session,executable)
    owner, repo = PROOF_REPO.split("/")
    number = arguments.get("discussion_number")
    fields = "id number title url body author{login} comments(last:20){nodes{author{login} body url createdAt}}"
    if number is None:
        search = await github_json(executable,"graphql",write={
            "query":"query($q:String!){search(type:DISCUSSION,query:$q,first:25){nodes{... on Discussion{"+fields+"}}}}",
            "variables":{"q":query}})
        threads = [thread for thread in search["data"]["search"]["nodes"]
                   if re.search(r"(?<![A-Za-z0-9-])"+re.escape(task_id)+r"(?![A-Za-z0-9-])",thread.get("title",""))]
    else:
        item = await github_json(executable,"graphql",write={
            "query":"query($owner:String!,$repo:String!,$number:Int!){repository(owner:$owner,name:$repo){discussion(number:$number){"+fields+"}}}",
            "variables":{"owner":owner,"repo":repo,"number":number}})
        thread = item["data"]["repository"]["discussion"]
        if not thread or not re.search(r"(?<![A-Za-z0-9-])"+re.escape(task_id)+r"(?![A-Za-z0-9-])",thread["title"]):
            raise LoginError("该讨论编号与原题号不匹配。")
        threads = [thread]
    if "body" not in arguments or len(threads)>1:
        return {"task_id":task_id,"discussions":threads,"search_url":search_url}
    if threads:
        thread = threads[0]
        for entry in [thread,*thread["comments"]["nodes"]]:
            if ((entry.get("author") or {}).get("login","").casefold()==login.casefold()
                    and entry["body"].strip()==body.strip()):
                return {"state":"already_posted","task_id":task_id,"url":entry["url"]}
        data = await github_json(executable,"graphql",write={
            "query":"mutation($id:ID!,$body:String!){addDiscussionComment(input:{discussionId:$id,body:$body}){comment{url}}}",
            "variables":{"id":threads[0]["id"],"body":body.strip()}})
        url = data["data"]["addDiscussionComment"]["comment"]["url"]
    else:
        info = await github_json(executable,"graphql",write={
            "query":"query($owner:String!,$repo:String!){repository(owner:$owner,name:$repo){id discussionCategories(first:25){nodes{id name}}}}",
            "variables":{"owner":owner,"repo":repo}})
        repository = info["data"]["repository"]
        category = next((c for c in repository["discussionCategories"]["nodes"] if c["name"].casefold()=="general"),None)
        if category is None:
            raise LoginError("原仓库的 General 讨论分类不可用。")
        data = await github_json(executable,"graphql",write={
            "query":"mutation($repo:ID!,$category:ID!,$title:String!,$body:String!){createDiscussion(input:{repositoryId:$repo,categoryId:$category,title:$title,body:$body}){discussion{url}}}",
            "variables":{"repo":repository["id"],"category":category["id"],"title":task_id,"body":body.strip()}})
        url = data["data"]["createDiscussion"]["discussion"]["url"]
    return {"state":"published","task_id":task_id,"url":url}


async def goldbach_peer_review(session, executable, name, arguments):
    from urllib.parse import urlencode
    base = "repos/"+PROOF_REPO
    target = arguments["target"].strip()
    post = name=="post_goldbach_peer_review"
    if post:
        body = arguments["body"]
        if (arguments.get("confirmed") is not True or not isinstance(body,str)
                or any(ord(c)<32 or ord(c)==127 for c in body) or not 1<=len(body.strip())<=50):
            raise LoginError("发布评语需要成员确认，正文为 1 至 50 字。")
        labels = [arguments.get("harness","unknown"), arguments.get("model","unknown")]
        if not all(isinstance(label,str) and re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9 ._:/+\-]{0,95}",label) for label in labels):
            raise LoginError("模型或工具名称格式无效。")
        tag = "/".join(label.lower() for label in labels if label!="unknown")
        formatted = "[agent-review"+("|"+tag if tag else "")+"] "+" ".join(body.split())
        login = await checked_github_actor(session,executable)
    limit = arguments.get("limit",20)
    if type(limit) is not int or not 1<=limit<=50:
        raise LoginError("评语分页数量须为 1 至 50。")
    task_lookup = bool(TASK_ID.fullmatch(target))
    head = None
    if re.fullmatch(r"#?[1-9][0-9]{0,8}",target) and not re.fullmatch(r"[0-9a-f]{40}",target):
        number = int(target.lstrip("#"))
        endpoint = f"{base}/pulls/{number}/reviews"
        if post:
            head = (await github_json(executable,f"{base}/pulls/{number}"))["head"]["sha"]
        reference = {"pr":number}
    else:
        if task_lookup:
            task = await proof_task(session,arguments.get("desk","goldbach"),target)
            proof_path = task.get("file") or ""
            if not re.fullmatch(r"lean/Conjectures/[A-Za-z0-9_/]+\.lean",proof_path):
                raise LoginError("该题暂无可定位的正式证明文件。")
            commits = await github_json(executable,base+"/commits?"+urlencode({"sha":"main","path":proof_path,"per_page":1}))
            if not commits:
                return {"state":"proof_not_published","task_id":target,"reviews":[]}
            sha = commits[0]["sha"]
        elif re.fullmatch(r"[A-Fa-f0-9]{7,40}",target):
            sha = target.lower()
            if len(sha)<40:
                sha = (await github_json(executable,f"{base}/commits/{sha}"))["sha"]
        else:
            raise LoginError("请提供原题号、提交 SHA 或 PR 编号。")
        if not re.fullmatch(r"[a-f0-9]{40}",sha):
            raise LoginError("GitHub 未返回有效的提交编号。")
        endpoint = f"{base}/commits/{sha}/comments"
        reference = {"commit":sha}
    reviews = await github_json(executable,endpoint+"?per_page=100",paginate=True)
    tagged = [review for review in reviews
              if REVIEW_TAG.match(review.get("body") or "") and review.get("state","").upper() not in {"DISMISSED","PENDING"}]
    if not post:
        if task_lookup:
            prs = await github_json(executable,f"{base}/commits/{sha}/pulls")
            for pr in prs[:2]:
                if pr.get("merged_at") and pr.get("merge_commit_sha")==sha and type(pr.get("number")) is int:
                    extra = await github_json(executable,f"{base}/pulls/{pr['number']}/reviews?per_page=100",paginate=True)
                    tagged.extend(review for review in extra if REVIEW_TAG.match(review.get("body") or "")
                                  and review.get("state","").upper() not in {"DISMISSED","PENDING"})
        tagged.sort(key=lambda r:r.get("submitted_at") or r.get("created_at") or "")
        return {**reference,"reviews":[{"author":(r.get("user") or {}).get("login"),
                                      "body":r["body"][:500],"url":r.get("html_url")} for r in tagged[-limit:]]}
    for existing in tagged:
        if (existing.get("user") or {}).get("login","").casefold()==login.casefold() and (head is None or existing.get("commit_id")==head):
            return {**reference,"state":"already_reviewed","url":existing.get("html_url")}
    payload = {"body":formatted}
    if head:
        payload.update(commit_id=head,event="COMMENT")
    posted = await github_json(executable,endpoint,write=payload)
    return {**reference,"state":"published","url":posted.get("html_url")}


def manual_github_link(reason, handle, challenge=None):
    return {
        "state": "manual_required", "reason": reason, "github_handle": handle,
        "challenge": challenge,
        "message": "可以沿用网页绑定。已有 challenge 时用这份校验文件创建非公开 Gist。"
                   "否则先调用 start_goldbach_link，建好后用 finish_goldbach_link 完成绑定。",
    }


async def link_github(session, handle):
    status = await session.call_tool("onboarding_status", {})
    if status.isError:
        return status
    identity = tool_object(status)
    linked = identity.get("goldbach") or {}
    linked_handle = linked.get("handle")
    if handle and linked_handle and handle.casefold() != linked_handle.casefold():
        return {"state": "github_account_mismatch", "expected_handle": handle, "linked_handle": linked_handle,
                "message": "此 AI4S 账号已有绑定。请使用原 GitHub 账号续期。"}
    if identity.get("github_verified_for_binding") and linked.get("contributor_active"):
        return {**linked, "state": "already_linked"}

    expected_handle = handle or linked_handle
    executable = shutil.which("gh")
    if not executable:
        return manual_github_link("github_cli_unavailable", expected_handle)
    try:
        active = await gh_api(executable, "user", "--jq", ".login")
    except (OSError, TimeoutError, ValueError):
        active = None
    if not valid_github_handle(active):
        return manual_github_link("github_cli_account_unavailable", expected_handle)
    if expected_handle and active.casefold() != expected_handle.casefold():
        return {"state": "github_account_mismatch", "expected_handle": expected_handle, "active_handle": active,
                "message": "当前 gh 登录的账号与本次绑定目标不同。请确认本人账号后再重试，或使用网页绑定。"}

    started = await session.call_tool("start_goldbach_link", {"github_handle": active})
    if started.isError:
        return started
    challenge = tool_object(started)
    files = challenge["files"]
    if (not isinstance(files, dict) or len(files) != 2 or "ai4s-account-link.txt" not in files
            or not all(isinstance(content, str) and content for content in files.values())):
        raise LoginError("AI4S 返回的 GitHub 绑定校验文件不完整。")
    link_id = challenge["link_id"]
    expires_at = challenge["expires_at"]
    payload = json.dumps({"public": False, "description": "AI4S account verification",
                          "files": {name: {"content": content} for name, content in files.items()}}).encode()
    try:
        created = await gh_api(executable, "gists", "--method", "POST", "--input", "-",
                               "--jq", "{id, owner: .owner.login, public}", payload=payload)
        gist = json.loads(created) if created else {}
    except (OSError, TimeoutError, ValueError):
        gist = {}
    gist_id = gist.get("id") if isinstance(gist, dict) else None
    if not isinstance(gist_id, str) or not GIST_ID.fullmatch(gist_id):
        return manual_github_link("github_cli_gist_create_failed", active, challenge)
    gist_owner = gist.get("owner")
    if gist.get("public") is not False or not valid_github_handle(gist_owner) or gist_owner.casefold() != active.casefold():
        return manual_github_link("github_cli_gist_identity_mismatch", active, challenge)

    finish = {"link_id": link_id, "secret_gist_url": f"https://gist.github.com/{gist_id}"}
    try:
        verified = await session.call_tool("finish_goldbach_link", finish)
        if not verified.isError:
            receipt = tool_object(verified)
            if receipt.get("linked") is True:
                deleted = None
                with suppress(OSError, TimeoutError, ValueError):
                    deleted = await gh_api(executable, f"gists/{gist_id}", "--method", "DELETE")
                return {**receipt, "state": "linked", "temporary_gist_removed": deleted is not None}
    except (OSError, KeyError, ValueError, httpx.HTTPError, ExceptionGroup):
        pass
    return {"state": "verification_pending", "github_handle": active, "finish_arguments": finish,
            "expires_at": expires_at,
            "message": "Gist 已创建。先用 ai4s_auth_status 确认绑定是否已生效。若未生效且校验还有效，"
                       "用 finish_arguments 调用 finish_goldbach_link 重试同一份校验。"}


@server.list_tools()
async def list_tools():
    local = [STATUS_TOOL, AUTH_TOOL, LOCAL_LEASE_TOOL, GITHUB_LINK_TOOL, SKILL_TOOL, PROMPT_TOOL, *PUBLIC_TOOLS, *PEER_TOOLS]
    try:
        token = await access_token()
        if token:
            async with upstream(token) as session:
                page = await session.list_tools()
                remote = page.tools.copy()
                while page.nextCursor:
                    page = await session.list_tools(cursor=page.nextCursor)
                    remote.extend(page.tools)
                local.extend(tool for tool in remote if tool.name not in {tool.name for tool in local})
    except (LoginError, OSError, ValueError, httpx.HTTPError, ExceptionGroup):
        pass
    return local


@server.call_tool(validate_input=False)
async def call_tool(name, arguments):
    try:
        if name == SKILL_TOOL.name:
            async with http_client() as client:
                response = await client.get(SKILL_PATH)
                response.raise_for_status()
            return {"name":"ai4s-task-workflow", "skill":response.text,
                    "sha256":hashlib.sha256(response.content).hexdigest(),
                    "resource_uri":"ai4s://skills/ai4s-task-workflow", "download_url":ORIGIN+SKILL_PATH}
        if name == PROMPT_TOOL.name:
            return await system_prompt()
        if name == AUTH_TOOL.name:
            record, action = await sign_in(arguments.get("username"), arguments.get("password"), arguments.get("mode", "auto"))
            async with credential_lock():
                save_credentials(record)
            await server.request_context.session.send_tool_list_changed()
            return {"state": "registered" if action == "register" else "signed_in"}
        if name == GITHUB_LINK_TOOL.name:
            if arguments.get("confirmed") is not True:
                raise LoginError("请先在对话中确认使用本机 GitHub CLI 创建一次性校验 Gist。")
            handle = arguments.get("github_handle")
            if handle is not None and not valid_github_handle(handle):
                raise LoginError("GitHub 用户名格式不正确。")
            async with github_link_lock:
                token = await access_token()
                if not token:
                    raise LoginError("请先调用 ai4s_sign_in 登录或注册。")
                async with upstream(token, timeout=45) as session:
                    result = await link_github(session, handle)
            if isinstance(result, dict) and result.get("state") in ("linked", "already_linked"):
                await server.request_context.session.send_tool_list_changed()
            return result
        if name in ("goldbach_service_status", "list_available_tasks", "read_task"):
            keys = ("desk", "task_id") if name == "read_task" else ("desk", "mode", "sort", "offset", "limit")
            if name == "read_task" and not arguments.get("task_id"):
                raise LoginError("查询题面需要 task_id。")
            endpoint = "goldbach-status.json" if name == "goldbach_service_status" else "goldbach-catalogue.json"
            params = {key: arguments[key] for key in keys if arguments.get(key) is not None}
            async with http_client(timeout=18) as client:
                response = await client.get("/connect/setup/" + endpoint, params=params)
            result = response.json()
            if response.status_code != 200:
                raise LoginError(result.get("error", "题库或公告暂不可读。"))
            return result
        token = await access_token()
        if not token:
            if name == STATUS_TOOL.name:
                return {"state": "signed_out", "next": AUTH_TOOL.name, "sign_in_prompt": SIGN_IN_PROMPT,
                        "registration_min_password_length": REGISTRATION_MIN_PASSWORD_LENGTH}
            raise LoginError("请先调用 ai4s_sign_in 登录或注册。")
        timeout = {"claim_goldbach_task": 70, "finish_goldbach_link": 45,
                   "list_available_tasks": 25, "read_goldbach_pr": 25, "declare_task_work": 25,
                   "submit_goldbach_proof": 75, "submit_completed_proof": 75}.get(name, 15)
        async with upstream(token, timeout=timeout) as session:
            if name in PEER_TOOL_NAMES:
                executable = shutil.which("gh")
                if name == "goldbach_task_discussion" and "body" not in arguments:
                    return await task_discussion(session,executable,arguments)
                if not executable:
                    raise LoginError("请在本机安装并登录 GitHub CLI。")
                if name == "goldbach_task_discussion":
                    return await task_discussion(session,executable,arguments)
                return await goldbach_peer_review(session,executable,name,arguments)
            if name == LOCAL_LEASE_TOOL.name:
                status = await session.call_tool("onboarding_status",{})
                if status.isError:
                    return status
                identity = tool_object(status)
                if not identity.get("github_verified_for_binding"):
                    raise LoginError("请先绑定本人的 GitHub。")
                handle = identity["goldbach"]["handle"].casefold()
                root = Path(os.environ.get("XDG_STATE_HOME") or Path.home()/".local"/"state")
                path = root/"goldbach"/"leases-v1.json"
                entries = json.loads(path.read_text()) if path.is_file() else []
                kind = arguments.get("kind","prove")
                matches = {item.get("token") for item in entries if isinstance(item,dict)
                           and str(item.get("handle","")).casefold()==handle and item.get("kind","prove")==kind
                           and item.get("problem","goldbach")==arguments.get("desk") and item.get("gap")==arguments.get("task_id")
                           and re.fullmatch(r"[A-Za-z0-9_-]{43}", str(item.get("token","")))}
                if len(matches)!=1:
                    return {"state":"no_unique_local_lease","next":"start_goldbach_lease_recovery",
                            "message":"未找到唯一的本机租约。丢失租约时可申请归还后重新登记。"}
                return await session.call_tool("restore_goldbach_claim",
                    {"desk":arguments["desk"],"task_id":arguments["task_id"],"kind":kind,"lease_token":matches.pop()})
            if name != STATUS_TOOL.name:
                result = await session.call_tool(name, arguments)
                if name == "finish_goldbach_link" and not result.isError:
                    await server.request_context.session.send_tool_list_changed()
                return result
            status = await session.call_tool("onboarding_status", {})
            if status.isError:
                return status
            return {"state": "signed_in", **tool_object(status)}
    except LoginError:
        raise
    except (OSError, ValueError, KeyError, httpx.HTTPError, ExceptionGroup):
        raise LoginError("AI4S 连接或授权状态检查失败。请检查直连，或重新登录。") from None


async def system_prompt():
    async with http_client(timeout=3) as client:
        response = await client.get(PROMPT_PATH)
        response.raise_for_status()
    if not response.headers.get("content-type","").lower().startswith("text/plain") or not response.text.strip():
        raise LoginError("AI4S 系统提示词格式有误。")
    return {"name":"ai4s-system-prompt","release":response.headers.get("x-ai4s-release"),
            "prompt":response.text,"sha256":hashlib.sha256(response.content).hexdigest(),
            "resource_uri":PROMPT_URI,"download_url":ORIGIN+PROMPT_PATH}


@server.list_resources()
async def list_resources():
    return [types.Resource(uri=PROMPT_URI,name="AI4S system prompt",mimeType="text/plain")]


@server.read_resource()
async def read_resource(uri):
    if str(uri) != PROMPT_URI:
        raise ValueError("unknown_ai4s_resource")
    return (await system_prompt())["prompt"]


async def main():
    try:
        preset = await asyncio.wait_for(system_prompt(),timeout=3)
    except (TimeoutError, LoginError, httpx.HTTPError):
        pass
    else:
        server.instructions = preset["prompt"] + "\n\n" + GITHUB_LINK_GUIDANCE
    async with stdio_server() as (read_stream, write_stream):
        await server.run(read_stream, write_stream, server.create_initialization_options(
            notification_options=NotificationOptions(tools_changed=True),
        ))


if __name__ == "__main__":
    asyncio.run(main())
