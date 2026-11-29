"""Member-authorized GitHub draft PR delivery for AI4S platform work."""
import base64
import hashlib
import json
import os
import re
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import quote

import httpx
from psycopg.types.json import Jsonb

import artifacts
import board
import issue_channel
from collaboration import connection
from goldbach import box

API = "https://api.github.com"
DEVICE = "https://github.com/login/device/code"
EXCHANGE = "https://github.com/login/oauth/access_token"
PROJECT = "ai4s-platform"


def client_id():
    value = os.environ.get("AI4S_GITHUB_CLIENT_ID")
    if value:
        return value
    try:
        return Path("/run/ai4s-github/client-id").read_text().strip()
    except FileNotFoundError:
        return ""


def platform_repo():
    repo = os.environ.get("AI4S_PLATFORM_REPO", "2423301519/AI4S").lower()
    if not re.fullmatch(board.GITHUB_REPO, repo) or any(p in (".", "..") for p in repo.split("/")):
        raise ValueError("github_delivery_not_configured")
    if repo == "cgandgameenginelearner/goldbach-proofs":
        raise ValueError("goldbach_use_private_submission")
    return repo


def settings():
    if not client_id():
        raise ValueError("github_delivery_not_configured")
    return client_id(), platform_repo()


def request(client, method, url, *, missing=False, **kwargs):
    try:
        res = client.request(method, url, **kwargs)
    except httpx.RequestError:
        raise ValueError("github_unavailable_retry_same_request") from None
    if missing and res.status_code == 404:
        return None
    if not res.is_success:
        raise ValueError(f"github_http_{res.status_code}")
    return res.json()


def actor(db, owner, binding):
    row = db.execute("""SELECT l.github_uid FROM goldbach_links l JOIN github_verified_bindings v
        ON l.github_uid=v.github_uid WHERE l.owner=%s AND v.binding_id=%s""", (owner, binding)).fetchone()
    if not row:
        raise ValueError("verify_github_identity_for_this_binding")
    return row[0]


def authorize(owner, binding, poll):
    app, repo = settings()
    cipher = box()
    with connection() as db, httpx.Client(headers={"Accept":"application/json"}, timeout=12, trust_env=False) as client:
        uid = actor(db, owner, binding)
        db.execute("""INSERT INTO github_delivery_grants(binding_id) VALUES (%s)
            ON CONFLICT DO NOTHING""", (binding,))
        state = db.execute("""SELECT github_uid,app_id,device_code,expires_at,next_poll,poll_seconds,token
            FROM github_delivery_grants WHERE binding_id=%s FOR UPDATE""", (binding,)).fetchone()
        now = datetime.now(timezone.utc)
        same = state[:2] == (uid,app)
        if not poll:
            resp = request(client,"POST",DEVICE,data={"client_id":app})
            interval = int(resp.get("interval",5))
            db.execute("""UPDATE github_delivery_grants SET github_uid=%s,app_id=%s,device_code=%s,
                expires_at=%s,next_poll=%s,poll_seconds=%s,token=NULL WHERE binding_id=%s""",
                (uid,app,cipher.encrypt(resp["device_code"].encode()),now+timedelta(seconds=resp["expires_in"]),
                 now+timedelta(seconds=interval),interval,binding))
            return {"state":"authorize_on_github","repository":repo,"verification_uri":"https://github.com/login/device",
                    "user_code":resp["user_code"],"expires_in":resp["expires_in"],"interval":interval}
        if not same or not state[3] or state[3] <= now:
            raise ValueError("start_github_delivery_authorization")
        if state[6]:
            return {"state":"authorized","repository":repo}
        if state[4] > now:
            return {"state":"pending","retry_after":max(1,int((state[4]-now).total_seconds())+1)}
        resp = request(client,"POST",EXCHANGE,data={"client_id":app,"device_code":cipher.decrypt(state[2]).decode(),
            "grant_type":"urn:ietf:params:oauth:grant-type:device_code"})
        if resp.get("error") in ("authorization_pending","slow_down"):
            delay = max(state[5] + (5 if resp["error"]=="slow_down" else 0),int(resp.get("interval",0)))
            db.execute("UPDATE github_delivery_grants SET next_poll=%s,poll_seconds=%s WHERE binding_id=%s",
                       (now+timedelta(seconds=delay),delay,binding))
            return {"state":"pending","retry_after":delay}
        if "access_token" not in resp:
            raise ValueError("github_authorization_denied_or_expired")
        token = resp["access_token"]
        identity = request(client,"GET",API+"/user",headers={"Authorization":"Bearer "+token})
        if identity["id"] != uid:
            raise ValueError("github_authorized_user_mismatch")
        db.execute("""UPDATE github_delivery_grants SET token=%s,device_code=NULL,expires_at=%s
            WHERE binding_id=%s""",(cipher.encrypt(token.encode()),now+timedelta(seconds=resp.get("expires_in",28800)),binding))
        return {"state":"authorized","repository":repo,"github_user":identity["login"]}


COMMIT = """
mutation($input:CreateCommitOnBranchInput!) {
  createCommitOnBranch(input:$input) { commit { oid } }
}
"""


def validated_files(files):
    if not 1 <= len(files) <= 100:
        raise ValueError("expected_1_to_100_source_files")
    additions = []
    total = 0
    for path, content in sorted(files.items()):
        if (len(path)>512 or any(part.lower() in ("",".","..",".git") for part in path.split("/"))
                or any(ord(c)<32 or c in "\\:" for c in path) or "\0" in content):
            raise ValueError("invalid_source_file")
        raw = content.encode()
        total += len(raw)
        if total > 2*1024*1024:
            raise ValueError("source_changes_over_2_mib")
        additions.append({"path":path,"contents":base64.b64encode(raw).decode()})
    return additions


def make_pr(client, repo, push_repo, base, base_sha, branch, title, additions, marker):
    # Pin the branch to the reviewed base. Only the compare-and-swap commit may advance it.
    src = "/repos/"+push_repo
    target = "/repos/"+repo
    current = request(client,"GET",src+"/git/ref/heads/"+branch,missing=True)
    if current is None:
        tip = request(client,"GET",target+"/git/ref/heads/"+quote(base,safe="/"))
        if tip["object"]["sha"] != base_sha:
            raise ValueError("base_revision_changed")
        current = request(client,"POST",src+"/git/refs",json={"ref":"refs/heads/"+branch,"sha":base_sha})
    head = current["object"]["sha"]
    if head == base_sha:
        payload = {"branch":{"repositoryNameWithOwner":push_repo,"branchName":branch},"expectedHeadOid":head,
                   "message":{"headline":title,"body":marker},"fileChanges":{"additions": additions}}
        result = request(client,"POST","/graphql",json={"query":COMMIT,"variables":{"input":payload}})
        if result.get("errors"):
            raise ValueError("github_commit_rejected_check_permissions_and_branch")
        head = result["data"]["createCommitOnBranch"]["commit"]["oid"]
    else:
        previous = request(client,"GET",src+"/git/commits/"+head)
        if previous["message"].strip() != title+"\n\n"+marker or [p["sha"] for p in previous["parents"]] != [base_sha]:
            raise ValueError("delivery_branch_changed")
    head_label = push_repo.split("/")[0]+":"+branch
    matches = request(client,"GET",target+"/pulls",params={"head":head_label,"base":base,"state":"all"})
    matches = [p for p in matches if (p["head"].get("repo") or {}).get("full_name","").lower()==push_repo.lower()]
    if len(matches)>1:
        raise ValueError("ambiguous_delivery_pull_request")
    pr = matches[0] if matches else request(client,"POST",target+"/pulls",json={
        "head":head_label,"base":base,"title":title,"body":marker,"draft":True})
    if pr["head"]["sha"] != head:
        raise ValueError("pull_request_head_changed")
    return {"url":pr["html_url"],"revision":head,"pr_number":pr["number"],"branch":branch,"draft":pr["draft"]}


def deliver(owner, binding, work_no, req, title, base_sha, files, use_fork, issue_number=0):
    app, repo = settings()
    if not board.SHA.fullmatch(base_sha) or not title.strip() or len(title)>160 or any(ord(c)<32 for c in title):
        raise ValueError("invalid_delivery_title_or_base_sha")
    additions = validated_files(files)
    number = artifacts.work_number(work_no)
    aw = artifacts.work_label(number)
    ref = issue_channel.closing_reference(issue_number)
    inputs = [repo,title,base_sha,files,use_fork]
    if ref:
        inputs.append(issue_number)
    fingerprint = hashlib.sha256(json.dumps(inputs,sort_keys=True).encode()).hexdigest()
    with connection() as db:
        uid = actor(db, owner, binding)
        if artifacts.owned_work(db,owner,number)[4] != PROJECT:
            raise ValueError("platform_project_work_required")
        db.execute("""INSERT INTO github_deliveries(work_no,request_id,digest,github_uid) VALUES (%s,%s,%s,%s)
            ON CONFLICT DO NOTHING""",(number,req,fingerprint,uid))
    with connection() as db:
        digest, original_uid, receipt = db.execute("""SELECT digest,github_uid,receipt FROM github_deliveries
            WHERE work_no=%s AND request_id=%s FOR UPDATE""",(number,req)).fetchone()
        if digest != fingerprint or original_uid != uid:
            raise ValueError("request_id_conflict")
        if not receipt:
            grant = db.execute("""SELECT token FROM github_delivery_grants WHERE binding_id=%s AND github_uid=%s
                AND app_id=%s AND token IS NOT NULL AND expires_at>now()""",(binding,uid,app)).fetchone()
            if not grant:
                raise ValueError("start_github_delivery_authorization")
            token = box().decrypt(grant[0]).decode()
            with httpx.Client(base_url=API,headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json"},
                              timeout=20,trust_env=False) as client:
                member = request(client,"GET","/user")
                if member["id"] != uid:
                    raise ValueError("github_authorized_user_mismatch")
                target = request(client,"GET","/repos/"+repo)
                push_repo = repo
                if use_fork:
                    push_repo = (member["login"]+"/"+repo.split("/")[1]).lower()
                    fork = request(client,"GET","/repos/"+push_repo)
                    if fork.get("parent",{}).get("id") != target["id"] or fork["owner"]["id"] != uid:
                        raise ValueError("authorized_personal_fork_required")
                branch = f"ai4s/{aw.lower()}/{req.hex}"
                marker = f"AI4S {aw}\nDelivery {req}\nSHA-256 {fingerprint}"
                if ref:
                    issue = request(client,"GET",f"/repos/{repo}/issues/{issue_number}")
                    if "pull_request" in issue:
                        raise ValueError("expected_issue_number")
                    marker += "\n\n" + ref
                receipt = make_pr(client,repo,push_repo,target["default_branch"],base_sha,branch,title,additions,marker)
                db.execute("UPDATE github_deliveries SET receipt=%s WHERE work_no=%s AND request_id=%s",
                           (Jsonb(receipt),number,req))
    link = board.link_reference(owner,aw,"pull_request",receipt["url"],receipt["revision"])
    return {**receipt,"work_no":aw,"aw_pr_no":link["aw_pr_no"],"repository":repo}


def bug_report(owner, binding, req, title, body, issue_number):
    app, repo = settings()
    if not body.strip() or len(body)>16000 or len(title)>160 or not 0<=issue_number<2**31:
        raise ValueError("invalid_bug_report")
    if not issue_number and not title.strip():
        raise ValueError("issue_title_required")
    digest = hashlib.sha256(json.dumps([repo,title,body,issue_number]).encode()).hexdigest()
    with connection() as db:
        uid = actor(db,owner,binding)
        row = db.execute("""SELECT token FROM github_delivery_grants WHERE binding_id=%s AND github_uid=%s
            AND app_id=%s AND token IS NOT NULL AND expires_at>now()""",(binding,uid,app)).fetchone()
        if not row:
            raise ValueError("start_github_delivery_authorization")
        token = box().decrypt(row[0]).decode()
    marker = f"<!-- ai4s-bug:{uid}:{req} -->"
    with httpx.Client(base_url=API,headers={"Authorization":"Bearer "+token},timeout=20,trust_env=False) as client:
        member = request(client,"GET","/user")
        if member["id"] != uid:
            raise ValueError("github_authorized_user_mismatch")
        issues = "/repos/"+repo+"/issues"
        endpoint = f"{issues}/{issue_number}/comments" if issue_number else issues
        if issue_number:
            target = request(client,"GET",f"{issues}/{issue_number}")
            if "pull_request" in target:
                raise ValueError("expected_issue_number")
        with connection() as db:
            new = db.execute("""INSERT INTO github_bug_reports(owner,request_id,digest) VALUES (%s,%s,%s)
                ON CONFLICT DO NOTHING RETURNING created_at""",(owner,req,digest)).fetchone()
            previous, created, receipt = db.execute("""SELECT digest,created_at,receipt FROM github_bug_reports
                WHERE owner=%s AND request_id=%s""",(owner,req)).fetchone()
            if previous!=digest:
                raise ValueError("request_id_conflict")
        if receipt:
            return receipt
        if new:
            payload = {"body":body+"\n\n"+marker}
            if not issue_number:
                payload["title"]=title
            try:
                item = request(client,"POST",endpoint,json=payload)
            except ValueError as exc:
                if str(exc) in ("github_http_401","github_http_403","github_http_404","github_http_422","github_http_429"):
                    with connection() as db:
                        db.execute("DELETE FROM github_bug_reports WHERE owner=%s AND request_id=%s AND receipt IS NULL",
                                   (owner,req))
                raise
        else:
            # A lost response may already have published the report. Never blindly POST it twice.
            params = {"per_page":100,"since":(created-timedelta(minutes=2)).isoformat()}
            if not issue_number:
                params.update(state="all",creator=member["login"],sort="created",direction="desc")
            item = None
            for page in range(1,11):
                rows = request(client,"GET",endpoint,params={**params,"page":page})
                item = next((r for r in rows if r["user"]["id"]==uid and (r.get("body") or "").endswith(marker)),None)
                if item or len(rows)<100:
                    break
            if not item:
                return {"state":"publication_unconfirmed","request_id":str(req),"repository":repo}
        receipt = {"state":"published","repository":repo,"issue_number":issue_number or item["number"],
                   "url":item["html_url"],"request_id":str(req)}
        with connection() as db:
            db.execute("UPDATE github_bug_reports SET receipt=%s WHERE owner=%s AND request_id=%s",
                       (Jsonb(receipt),owner,req))
        return receipt
