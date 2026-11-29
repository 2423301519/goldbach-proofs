"""Exercise the release through its ASGI/MCP interface in an isolated PostgreSQL schema."""
import asyncio
import base64
import hashlib
import json
import logging
import os
import re
import secrets
import sys
import uuid
from pathlib import Path
from urllib.parse import parse_qs,urlsplit
from unittest.mock import patch

import httpx
import psycopg
from psycopg import sql

sys.path.insert(0,os.getcwd())
import collaboration as coll
import artifacts
import chat_data
import service
import goldbach_import
from integrations import CI_INDEX_URL, CONTAINER_REFERENCE, QUNXU_GROUP, activate_ci_profile, import_ci_attestation, import_ci_index, qunxu_records
from login import CHAT_CALLBACK,ISSUER,LOGIN_ORIGIN,RESOURCE

logging.disable(logging.WARNING)
HEADERS={"Accept":"application/json, text/event-stream"}

async def check():
    with service.connection() as db:
        db.execute(Path("schema.sql").read_text())
        db.execute("""INSERT INTO catalogue_tasks SELECT * FROM public.catalogue_tasks
                   WHERE statement IS NOT NULL ORDER BY desk,task_id LIMIT 1""")
        desk,task,statement_hash,statement=db.execute("SELECT desk,task_id,statement_hash,statement FROM catalogue_tasks").fetchone()
    async with service.transport.router.lifespan_context(service.transport):
      async with httpx.AsyncClient(transport=httpx.ASGITransport(app=service.app),base_url=ISSUER,headers=HEADERS) as c:
        async def tool(n,args,token=None,error=None,path="/mcp"):
            payload={"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":n,"arguments":args}}
            headers={"Authorization":"Bearer "+token} if token else {}
            res=await c.post(path,json=payload,headers=headers)
            res.raise_for_status();result=res.json()["result"]
            if error:
                assert result["isError"] and error in result["content"][0]["text"],(n,error)
                return
            if result["isError"]:raise AssertionError((n,result["content"][0]["text"]))
            if "structuredContent" in result:
                data=result["structuredContent"]
                return data.get("result",data)
            parts=[json.loads(item["text"]) for item in result["content"]]
            return parts if n in ("list_chat_groups","list_publications") else parts[0]

        async def account(label):
            credentials = {"username": label, "password": secrets.token_urlsafe(25), "agent": "role-fixture"}
            assert (await c.post("/account/register", json={**credentials, "role": "admin"})).status_code == 201
            binding = (await c.post("/account/bind", json=credentials)).json()
            return credentials, binding

        def verified_github(binding, github_uid, handle):
            with service.connection() as db:
                db.execute("""INSERT INTO goldbach_links(owner,github_uid,handle,contributor,expires_at)
                    VALUES(%s,%s,%s,%s,0)""", (binding["user_id"], github_uid, handle, b"fixture"))
                db.execute("INSERT INTO github_verified_bindings VALUES(%s,%s)",
                           (binding["binding_id"], github_uid))

        part, normal = await account("fixture.normal")
        secret = part["password"]
        maint_account, maint = await account("fixture.maint")
        assert (await c.post("/account/maintainer-bind", json={"username": maint_account["username"]})).status_code == 404
        try:
            coll.set_github_role(7001, "maintainer", "Unverified fixture")
        except ValueError as exc:
            assert str(exc) == "verified_github_identity_required"
        else:
            raise AssertionError("unverified candidate was granted an internal role")
        verified_github(maint, 7001, "fixture-maint")
        assert (await tool("onboarding_status", {}, maint["token"]))["role"] == "participant"
        assert coll.set_github_role(7001, "maintainer", "Fixture approval")["changed"]
        assert not coll.set_github_role(7001, "maintainer", "Fixture replay")["changed"]
        status = await tool("onboarding_status", {}, maint["token"])
        assert status["role"] == status["approved_role"] == "maintainer" and status["github_verified_for_binding"]
        fresh_password = (await c.post("/account/bind", json=maint_account)).json()
        status = await tool("onboarding_status", {}, fresh_password["token"])
        assert status["role"] == "participant" and status["approved_role"] == "maintainer"
        assert not status["github_verified_for_binding"]
        assert (await tool("list_chat_groups", {}, maint["token"]))
        await tool("read_group_messages", {"group":"code"}, None, "registration_and_binding_required")
        print("PASS password registration, verified GitHub grant, binding scope and old login removal")

        requirements=await tool("environment_requirements",{},normal["token"])
        assert requirements["repository_reference"]["authority"]=="upstream_repository_reference"
        assert not requirements["verified"] and requirements["active_ci_evidence"] is None
        expected = {**requirements["container_reference"]["expected"],
                    **{f"file:{name}": value for name, value in requirements["repository_reference"]["files_sha256"].items()}}
        args = {"profile_id": CONTAINER_REFERENCE["id"], "observed": expected}
        await tool("compare_environment", args, error="registration_and_binding_required")
        compare = await tool("compare_environment", args, normal["token"])
        assert compare["matches"] and compare["work_enabled"]
        assert not compare["review_environment"]["verified"]
        legacy = {**expected, "network": "none", "mathlib_offline_probe": "passed"}
        assert await tool("compare_environment", {**args, "observed": legacy}, normal["token"]) == compare
        observed = {**expected, "platform":"linux/arm64"}
        observed.pop("lake_binary_sha256")
        difference = await tool("compare_environment", {**args,"observed":observed}, normal["token"])
        assert not difference["matches"] and difference["fields"]["platform"]["state"]=="mismatch"
        assert difference["fields"]["lake_binary_sha256"]["state"]=="missing"
        version_only = {name:value for name,value in expected.items()
                        if name not in {"image","image_id","root_filesystem"}}
        current = {**args,"observed":version_only,"environment_mode":"current_container"}
        compared = await tool("compare_environment",current,normal["token"])
        assert compared["matches"] and compared["environment_mode"]=="current_container"
        assert compared["work_enabled"] and "image" not in compared["fields"]
        assert not compared["review_environment"]["verified"]
        default = await tool("compare_environment",{**args,"observed":version_only},normal["token"])
        assert not default["matches"] and default["fields"]["image"]["state"]=="missing"
        mismatch = await tool("compare_environment",{**current,"observed":{
            **version_only,"lean_binary_sha256":"0"*64}},normal["token"])
        assert not mismatch["matches"] and mismatch["fields"]["lean_binary_sha256"]["state"]=="mismatch"
        setup = await tool("get_environment_setup",{})
        assert not setup["execution_modes"]["current_container"]["docker_required"]
        assert "--current-container" in setup["guide"]
        prompt_response = await c.post("/mcp",json={"jsonrpc":"2.0","id":3,"method":"prompts/get",
            "params":{"name":"bootstrap_lean_container","arguments":{}}})
        guide = prompt_response.json()["result"]["messages"][0]["content"]["text"]
        assert "本地自检" in guide and "断网" not in guide
        file_response = await c.post("/mcp",json={"jsonrpc":"2.0","id":3,"method":"resources/read",
            "params":{"uri":"ai4s://setup/goldbach_container_profile.json"}})
        assert CONTAINER_REFERENCE["id"] in file_response.json()["result"]["contents"][0]["text"]
        prompt = await tool("get_ai4s_system_prompt",{})
        init = await c.post("/mcp",json={"jsonrpc":"2.0","id":5,"method":"initialize","params":{
            "protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"preset-fixture","version":"1"}}})
        assert init.json()["result"]["instructions"] == prompt["prompt"]
        downloaded_prompt = await c.get("/connect/setup/AI4S-SYSTEM-PROMPT.md")
        assert downloaded_prompt.text == prompt["prompt"]
        assert downloaded_prompt.headers["x-ai4s-release"] == prompt["release"]
        prompt_resource = await c.post("/mcp",json={"jsonrpc":"2.0","id":6,"method":"resources/read",
            "params":{"uri":prompt["resource_uri"]}})
        assert prompt_resource.json()["result"]["contents"][0]["text"] == prompt["prompt"]
        assert hashlib.sha256(downloaded_prompt.content).hexdigest() == prompt["sha256"]
        assert (await tool("onboarding_status",{}))["connection_status"] == "reachable_unbound"
        bound_prompt = await tool("onboarding_status",{},normal["token"])
        assert (bound_prompt["connection_status"],bound_prompt["system_prompt_sha256"]) == ("bound",prompt["sha256"])
        assert bound_prompt["system_prompt_check"]["status"] == "not_compared"
        for digest, expected in [(prompt["sha256"], "match"), ("0"*64, "mismatch"), ("bad", "invalid_digest")]:
            checked = await tool("onboarding_status",{"observed_system_prompt_sha256":digest},normal["token"])
            assert checked["system_prompt_check"]["status"] == expected
            assert checked["system_prompt_check"]["mode"] == "advisory"
            assert all(checked[field] == bound_prompt[field] for field in ("binding_id","role","next","work_enabled"))
        print("PASS canonical AI4S prompt in initialize, resource, tool, HTTPS and connection status")
        skill = await tool("get_ai4s_skill",{})
        download = await c.get("/connect/setup/ai4s-task-workflow.SKILL.md")
        assert download.status_code == 200 and download.text == skill["skill"]
        assert hashlib.sha256(download.content).hexdigest() == skill["sha256"]
        skill_resource = await c.post("/mcp",json={"jsonrpc":"2.0","id":4,"method":"resources/read",
            "params":{"uri":skill["resource_uri"]}})
        assert skill["skill"] == skill_resource.json()["result"]["contents"][0]["text"]
        print("PASS AI4S Skill accessible via MCP tool, resource, and public download")
        print("PASS container prompt, match and mismatch reports without bypassing CI")
        ci_index={"source":CI_INDEX_URL,"modules":{"Conjectures.Example":"a"*64},
            "fetched_at":"2026-11-29T10:00:00+00:00","upstream_modified_at":"2026-11-29T09:00:00+00:00"}
        assert import_ci_index(ci_index)["stored"]
        older={**ci_index,"upstream_modified_at":"2026-11-28T09:00:00+00:00"}
        assert not import_ci_index(older)["stored"]
        indexed=await tool("ci_import_status",{"module":"Conjectures.Example"})
        assert indexed["module_sha256"]=="a"*64 and indexed["module_count"]==1
        assert (await tool("ci_import_status",{"module":"Conjectures.Missing"}))["module_sha256"] is None
        print("PASS pinned environment reference and real-shaped CI import index")

        source_page={"group":QUNXU_GROUP,"hasMore":False,"messages":[
            {"id":2,"observed_at":1795946401000,"sender":"fixture","text":"second"},
            {"id":1,"observed_at":1795946400000,"sender":"fixture","text":"first"}]}
        archive=list(qunxu_records(None,lambda _:source_page))
        assert [r["source_id"] for r in archive]==["qunxu-5:1","qunxu-5:2"]
        assert archive[0]["timestamp_basis"]=="observed_at"
        assert len(list(qunxu_records("qunxu-5:1",lambda _:source_page)))==1
        assert not list(qunxu_records("qunxu-5:2",lambda _:source_page))
        assert coll.import_messages("group-5",archive)["inserted"]==2
        assert coll.import_messages("group-5",archive)["unchanged"]==2
        print("PASS five-group backfill, incremental cursor and replay")

        report = {"title": "CI 环境无法核验", "body": "连接后一直等待基线。", "request_id": str(uuid.uuid4())}
        await tool("submit_feedback", report, error="registration_and_binding_required")
        received, replay = await asyncio.gather(
            tool("submit_feedback", report, normal["token"]),
            tool("submit_feedback", report, normal["token"]),
        )
        assert received == replay and received["state"] == "recorded"
        assert received["visibility"] == "maintainers" and not received["published"]
        await tool("submit_feedback", {**report, "body": "changed"}, normal["token"], "request_id_conflict")
        assert await tool("submit_feedback", {**report, "public": True}, normal["token"]) == received
        published = await tool("submit_feedback", {**report, "request_id":str(uuid.uuid4()), "public":True}, normal["token"])
        assert published["state"] == "github_web_submission_required" and not published["published"]
        await tool("list_feedback", {}, normal["token"], "tool_permission_denied")
        rows = await tool("list_feedback", {"limit":1}, maint["token"])
        [saved] = rows["reports"]
        assert saved["feedback_id"] == received["feedback_id"] and saved["title"] == report["title"]
        assert saved["body"] == report["body"] and saved["user_id"] == normal["user_id"]
        assert rows["next_after"] == saved["feedback_id"]
        assert not (await tool("list_feedback", {"after":rows["next_after"]}, maint["token"]))["reports"]
        claim_query = {"desk": desk, "task_id": task}
        with patch.object(service, "public_response", return_value=(None, "2026-11-29T00:00:00+00:00")):
            assert (await tool("task_claim_counts", claim_query, normal["token"]))["task_id"] == task
            reference = await tool("task_reference_package", claim_query, normal["token"])
            assert reference["task_id"] == task and reference["statement"] == statement
        await tool("claim_lean_review", {}, normal["token"], "awaiting_ci_manifest")
        print("PASS feedback before CI, attribution, retry, private listing and pagination")

        fetched_at = "2026-11-29T00:00:00+00:00"
        solved = {"id": task, "statement": statement, "resolved": True, "proved": False, "points": None}
        with patch.object(service, "public_response", return_value=(solved, fetched_at)):
            detail = await tool("read_task", claim_query, normal["token"])
            assert detail["resolution_status"] == "resolved" and detail["resolution_source"] == "live"
            assert detail["upstream_points"] is None and detail["points_status"] == "not_applicable"
        with patch.object(service, "public_response", return_value=({"gaps":[solved],"total":1}, fetched_at)):
            [result] = await tool("search_tasks", {"desk":desk,"query":task}, normal["token"])
            assert result["resolution_status"] == "resolved"
        unsolved = {**solved, "id": "L-goldbach-fixture-open", "resolved": False, "points": 7, "role": "lemma"}
        with patch.object(service, "public_response", return_value=({"tasks":[solved,unsolved],"available":1}, fetched_at)):
            options = await tool("list_available_tasks", {"desk":desk}, normal["token"])
            assert [(item["task_id"],item["resolution_status"]) for item in options["tasks"]] == [(unsolved["id"],"open")]
        print("PASS Goldbach resolution, retired points and filtering of claim candidates")

        high = {"id":"L-goldbach-fixture-high", "role":"lemma", "points":200,
                "active_claims":1, "pending_verifications":0}
        low = {**high, "id":"L-goldbach-fixture-low", "points":1, "active_claims":0}
        challenge = {**high, "id":"L-goldbach-fixture-challenge", "challenge_only":True}
        open_target = {**high, "id":"L-goldbach-fixture-target", "role":"target"}
        cut = {**high, "id":"L-goldbach-cut-598fb96fc5c6a885fcb810bb"}
        equivalent = {**high, "id":"L-goldbach-goldbach-equivalence",
                      "plain_statement":{"en":"Equivalent to the strong Goldbach conjecture"}}

        conjecture = {**high, "id":"L-goldbach-grimmelt-log-endpoint",
                      "plain_statement":{"en":"Conjecture: a polylogarithmic endpoint loss"}}

        async def selection_page(url, **kwargs):
            offset = int(parse_qs(urlsplit(url).query)["offset"][0])
            records = [high, challenge, open_target, cut, equivalent, conjecture, solved] if offset == 0 else [low]
            return {"tasks":records, "available":250}, fetched_at

        with patch.object(service, "public_response", side_effect=selection_page):
            default = await tool("list_available_tasks", {"desk":desk}, normal["token"])
            expected = [low["id"], high["id"]]
            assert [t["task_id"] for t in default["tasks"]] == expected
            assert default["sampled_offsets"] == [0,150] and default["next_offset"] == 100
            assert default["excluded"] == {"upstream_challenge_only":1, "generated_cut_premise":1,
                                           "open_research_target":3, "resolved_or_closed":1}
            for order in ("points_asc", "points_desc", "random"):
                out = await tool("list_available_tasks", {"desk":desk,"sort":order}, normal["token"])
                ids = [t["task_id"] for t in out["tasks"]]
                assert out["sort"] == order and out["sort_scope"] == "sampled_live_candidates"
                assert set(ids) == set(expected)
                if order != "random":
                    assert ids == (expected if order == "points_asc" else expected[::-1])
            research = await tool("list_available_tasks", {"desk":desk,"mode":"all","offset":0}, normal["token"])
            assert cut["id"] in {t["task_id"] for t in research["tasks"]}
            await tool("list_available_tasks", {"desk":desk,"sort":"unknown"}, normal["token"],
                       "invalid_task_selection")
        with patch.object(service, "public_response", return_value=({"tasks":[cut,challenge],"available":2},fetched_at)):
            empty = await tool("list_available_tasks", {"desk":desk}, normal["token"])
            assert empty["tasks"] == [] and empty["selection_state"] == "no_recommended_in_sample"
        print("PASS practical screening, live offsets, empty result, both point orders and random")

        pr_number = 4929
        child_id = "L-goldbach-cut-598fb96fc5c6a885fcb810bb"
        head = "e" * 40
        known_run = 1795868866535343
        origin = {"pr":pr_number,"run":known_run,"head":head}
        reduction = {"pr":pr_number,"run_id":known_run,"head":head,"children":[child_id]}
        parent_detail = {**solved, "latest":{"run_id":known_run,"check_id":76}, "cut_origin":origin,
                         "cuts":[reduction, {**reduction,"head":"a"*40,"run_id":999}]}

        async def number_source(url, **kwargs):
            if url.startswith(service.GITHUB_PROOF_API + "/pulls/"):
                return {"number":pr_number,"title":"Cut","state":"closed","merged":True,
                        "base":{"repo":{"full_name":service.PROOF_REPOSITORY}},
                        "head":{"ref":f"{desk}/{task}/x","sha":head}}, fetched_at
            if "/api/records" in url:
                record = {"lemma_id":task,"run_id":known_run,"run_attempt":2,"pr":0,"check_id":76}
                return {"total":1,"results":[record],"next":f"{known_run}-2"}, fetched_at
            return parent_detail, fetched_at

        with patch.object(service, "public_response", side_effect=number_source):
            detail = await tool("read_task", claim_query, normal["token"])
            assert detail["upstream_references"][1]["pr_number"] == pr_number
            pr = await tool("read_goldbach_pr", {"pr_url":f"{service.REFERENCE['repository']}/pull/{pr_number}"},
                            normal["token"])
            assert pr["pr_number"] == pr_number and [v["task_id"] for v in pr["tasks"]] == [task,child_id]
            assert [r["run_id"] for r in pr["confirmed_ci_records"]] == [known_run]
            aw_pr = f"AW-PR-{service.PROOF_REPOSITORY.lower()}#{pr_number}"
            assert pr["aw_pr_no"] == aw_pr == detail["upstream_references"][1]["aw_pr_no"]
            assert (await tool("read_goldbach_pr", {"aw_pr_no":aw_pr}, normal["token"])) == pr
            page = await tool("list_goldbach_ci_records", {"desk":desk}, normal["token"])
            assert page["next_before"] == f"{known_run}-2"
            [record] = page["records"]
            assert record["run_attempt"] == 2 and record["pr_number"] is None and record["check_id"] == 76
        print("PASS original task, PR and CI identifiers with confirmed SHA and private no-PR marker")

        with service.connection() as db:
            digest="a"*64
            db.execute("INSERT INTO ci_manifests VALUES (%s,true)",(digest,))
            for bound in (normal,maint):
                db.execute("INSERT INTO ci_attestations VALUES (%s,%s,now()+interval '1 hour',%s)",
                           (bound["binding_id"],digest,str(uuid.uuid4())))
        timestamp = "2026-11-29T00:00:00+00:00"
        live = {"id": task, "active_claims": 0, "pending_verifications": 3}
        with patch.object(service, "public_response", return_value=(live, timestamp)):
            counts = await tool("task_claim_counts", claim_query, normal["token"])
            assert (counts["active_claims"], counts["pending_verifications"], counts["claim_counts_status"]) == (0, 3, "reported")
            assert counts["claims_checked_at"] == timestamp and counts["claims_source"].startswith("https://www.goldbach.tech/")
        with patch.object(service, "public_response", return_value=(None, timestamp)):
            counts = await tool("task_claim_counts", claim_query, normal["token"])
            assert counts["active_claims"] is None and counts["pending_verifications"] is None
            assert counts["claim_counts_status"] == "upstream_unavailable"
            ref = await tool("task_reference_package",claim_query,normal["token"])
            assert ref["statement_sha256"]==statement_hash and ref["environment_authority"]=="upstream_repository_reference"
        print("PASS per-task claims, zero vs unknown, pending verifications and source timestamp")

        storage={}
        outage = set()

        def fake_oss(method,key,*,version=None,content=None,sha=None,size=None):
            if method=="PUT":
                if any(prefix in key for prefix in outage):
                    raise artifacts.StorageUnavailable("oss_write_failed")
                data=content.read()
                assert len(data)==size and hashlib.sha256(data).hexdigest()==sha
                assert storage.get((key,"fixed-provider-id"), data) == data
                storage[(key,"fixed-provider-id")]=data
                return "fixed-provider-id"
            return content.write(storage[(key,version)])

        created_args={"title":"Isolated work","summary":"Independent numbering","request_id":str(uuid.uuid4())}
        with patch.object(artifacts,"gateway",side_effect=fake_oss):
            outage.add("/registry/works/")
            await tool("create_work",created_args,normal["token"],"oss_write_failed")
            with service.connection() as db:
                reserved = db.execute("SELECT number FROM ai4s_works WHERE request_id=%s",
                                      (created_args["request_id"],)).fetchone()[0]
            outage.clear()
            assert artifacts.sync_number_registry()["failed"] == 0
            work=await tool("create_work",created_args,normal["token"])
            assert work["work_no"]==artifacts.work_label(reserved) and work["project_id"]=="ai4s-platform"
            assert await tool("create_work",created_args,normal["token"])==work
            assert json.loads(storage[(artifacts.work_key(reserved),"fixed-provider-id")])["work_no"]==work["work_no"]
        old_work=work["work_no"].replace("AW-","AI4S-WORK-")
        assert (await tool("read_work_files",{"work_no":old_work},normal["token"]))["work_no"]==work["work_no"]
        await tool("read_work_files",{"work_no":work["work_no"]},maint["token"],"work_not_found")

        max_plan={"work_no":work["work_no"],"name":"max.bin","sha256":"a"*64,
                  "size_bytes":104857600,"request_id":str(uuid.uuid4())}
        assert (await tool("prepare_work_file",max_plan,normal["token"]))["state"]=="pending"
        await tool("prepare_work_file",{**max_plan,"size_bytes":104857601},normal["token"],
                   "invalid_artifact_size_or_digest")

        async def store_bytes(payload, version):
            upload_args={"work_no":work["work_no"],"name":"proof.lean","sha256":hashlib.sha256(payload).hexdigest(),
                         "size_bytes":len(payload),"base_version":version,"request_id":str(uuid.uuid4())}
            plan=await tool("prepare_work_file",upload_args,normal["token"])
            route=plan["upload_path"]
            credentials={"Authorization":"Bearer "+normal["token"]}
            denied=await c.put(route,content=payload,headers={"Authorization":"Bearer "+maint["token"]})
            assert denied.status_code==404
            assert (await c.put(route,content=b"wrong digest",headers=credentials)).status_code==400
            done=await c.put(route,content=payload,headers=credentials)
            assert done.status_code==200,done.status_code
            assert (await c.put(route,content=payload,headers=credentials)).json()==done.json()
            return done.json()

        with patch.object(artifacts,"gateway",side_effect=fake_oss):
            first=await store_bytes(b"theorem one : True := trivial\n",0)
            second=await store_bytes(b"theorem two : True := trivial\n",1)
            assert first["file_no"]==second["file_no"] and first["file_version"].endswith("-001")
            assert second["file_version"].endswith("-002") and len(storage)==5
            first_receipt=json.loads(storage[(artifacts.version_key(*artifacts.fixed_number(first["file_version"])),
                                              "fixed-provider-id")])
            assert first_receipt["work_no"]==work["work_no"] and first_receipt["file_version"]==first["file_version"]
            old_path=first["download_path"].replace("/AF-","/AI4S-FILE-")
            assert (await c.get(old_path,headers={"Authorization":"Bearer "+normal["token"]})).status_code==200
            history=await tool("file_version_history",{"file_no":first["file_no"]},normal["token"])
            assert [row["file_version"] for row in history["versions"]]==[second["file_version"],first["file_version"]]
            good=await c.get(first["download_path"],headers={"Authorization":"Bearer "+normal["token"]})
            assert good.content==b"theorem one : True := trivial\n"
            assert (await c.get(first["download_path"],headers={"Authorization":"Bearer "+maint["token"]})).status_code==404

        print("PASS AI4S work/file numbers, private uploads, checked versions, replay and binary download")
        task_args = {"project_id":"ai4s-platform","title":"Upgrade MCP",
                     "description":"Publish the tested container release.","request_id":str(uuid.uuid4())}
        await tool("publish_board_task",task_args,normal["token"],"tool_permission_denied")
        board_task = await tool("publish_board_task",task_args,maint["token"])
        assert await tool("publish_board_task",task_args,maint["token"]) == board_task
        target = {"task_id":board_task["task_id"]}
        reminder = await tool("prepare_board_task_reminder",target,normal["token"])
        start = {**target,"reminder_id":reminder["reminder_id"]}
        await tool("start_board_task",start,normal["token"],"ai4s_task_reminder_not_ready")
        await tool("report_task_work",{"reminder_id":reminder["reminder_id"],"scheduler_ref":"schedule:board-fixture",
                    "state":"ready","request_id":str(uuid.uuid4())},normal["token"])
        with patch.object(artifacts,"gateway",side_effect=fake_oss):
            activity=await tool("start_board_task",start,normal["token"])
            assert (await tool("start_board_task",start,normal["token"]))["work_no"]==activity["work_no"]
        assert (await tool("read_board_task",target,normal["token"]))["working_count"]==1
        await tool("read_board_task",{**target,"include_workers":True},normal["token"],"tool_permission_denied")
        workers=await tool("read_board_task",{**target,"include_workers":True},maint["token"])
        assert workers["workers"][0]["ai4s_user_id"]==normal["user_id"]
        aw={"work_no":activity["work_no"]}
        pr="https://github.com/AI4S/platform/pull/12"
        with patch.object(artifacts,"gateway",side_effect=fake_oss):
            linked = await tool("link_work_reference",{**aw,"kind":"pull_request","url":pr,
                                "revision":"a"*40},normal["token"])
        alias = "AW-PR-ai4s/platform#12"
        assert linked["aw_pr_no"] == alias
        receipt = next(data for (key,_),data in storage.items() if "/registry/pr/" in key)
        assert json.loads(receipt)["aw_pr_no"] == alias
        assert (await tool("find_my_work",{"reference_url":alias},normal["token"]))["works"][0]["work_no"]==aw["work_no"]
        assert (await tool("find_my_work",{"reference_url":pr},normal["token"]))["works"][0]["work_no"]==aw["work_no"]
        assert not (await tool("find_my_work",{"reference_url":pr},maint["token"]))["works"]
        done={"request_id":str(uuid.uuid4()),"state":"completed","summary":"Published a tested release",**aw}
        progress=await tool("report_work_progress",done,normal["token"])
        assert await tool("report_work_progress",done,normal["token"])==progress
        saved=await tool("read_work",aw,normal["token"])
        assert saved["board_task_id"]==board_task["task_id"] and saved["updates"][0]["state"]=="completed"
        assert saved["task"]["reminder_id"]==reminder["reminder_id"] and saved["task"]["state"]=="stopped"
        assert saved["task"]["last_report_at"]
        stopped=await tool("task_reminder_status",{"reminder_id":reminder["reminder_id"]},normal["token"])
        assert stopped["stop_schedule"]
        finished=await tool("read_board_task",target,normal["token"])
        assert finished["working_count"]==0 and finished["state"]=="open"
        closed={**target,"expected_revision":board_task["revision"]}
        assert (await tool("close_board_task",closed,maint["token"]))["state"]=="closed"
        print("PASS AW/AF OSS registry, board roles, reminders, work history and PR reverse lookup")

        commit = "a" * 40
        formal = {"id": 12345, "app": {"id": 5932842, "slug": "goldbach-proof-ci"},
                  "name": "Goldbach CI / formal Lean verdict", "head_sha": commit,
                  "status": "completed", "conclusion": "success"}
        check_request = {"check_run_id": 12345, "expected_head_sha": commit}
        with patch.object(service, "public_response", return_value=(formal, timestamp)):
            assert (await tool("read_ci_check", check_request, normal["token"]))["verdict"] == "passed"
            wrong = {**check_request,"expected_head_sha":"b"*40}
            await tool("read_ci_check", wrong, normal["token"], "goldbach_check_commit_mismatch")
        with patch.object(service, "public_response", return_value=({**formal,"app":{}}, timestamp)):
            await tool("read_ci_check", check_request, normal["token"], "not_a_goldbach_formal_check")
        print("PASS formal GitHub check identity and pinned proof commit")
        await tool("list_chat_groups",{},normal["token"],"tool_permission_denied")
        await tool("read_group_messages",{"group":"code"},normal["token"],"tool_permission_denied")
        await tool("publish_task",{"desk":desk,"task_id":task,"statement_sha256":statement_hash},normal["token"],"tool_permission_denied")
        doc={"source_id":"fixture1","sender":"test","body":"example","sent_at":"2026-11-29T00:00:00Z"}
        assert coll.import_messages("code",[doc,{**doc,"source_id":"fixture2","kind":"summary"}])["inserted"]==2
        assert coll.import_messages("code",[doc])["unchanged"]==1
        try:coll.import_messages("code",[{**doc,"source_id":"fixture3"},{**doc,"sender":"conflict"}])
        except ValueError as ex:assert str(ex)=="conflicting_source_id"
        else:raise AssertionError("conflict accepted")
        groups=await tool("list_chat_groups",{},maint["token"])
        assert len(groups)==6 and sum(g["records"] for g in groups)==4
        archive=await tool("read_group_messages",{"group":"group-5"},maint["token"])
        assert all(item["timestamp_basis"]=="observed_at" for item in archive["messages"])
        page=await tool("read_group_messages",{"group":"code","limit":1,"query":"example"},maint["token"])
        assert page["has_more"] and len(page["messages"])==1
        page2=await tool("read_group_messages",{"group":"code","limit":1,"after":page["next_after"]},maint["token"])
        assert not page2["has_more"] and page2["messages"][0]["kind"]=="summary"
        assert not (await tool("read_group_messages",{"group":"group-3"},maint["token"]))["messages"]
        print("PASS six groups, normal-user denial, group isolation, search, pagination, import replay and rollback")

        live_group = "fixture-group"
        await tool("list_live_chat_groups",{},normal["token"],"tool_permission_denied")
        await tool("read_live_group_messages",{"group_id":live_group},normal["token"],"tool_permission_denied")
        with patch.dict(os.environ,{"AI4S_LIVE_CHAT_SETTINGS":"/unconfigured-ai4s-fixture/settings.json"}):
            await tool("list_live_chat_groups",{},maint["token"],"live_chat_not_configured")
        chat_cfg = chat_data.Settings("https://fixture.invalid/chat-data","fixture-credential",frozenset({live_group}))
        live_fixture = {"group_id":live_group,"record_id":"source-record","sender":"fixture-sender",
                        "sender_id":"private-sender-id","seq":5,"timestamp":1795965000,"type":1,"body":"fixture text"}
        async def fixture_live(config, endpoint, params=None):
            assert config is chat_cfg
            if endpoint == "v1/groups":
                return {"groups":[{"id":live_group,"name":"Fixture group","message_count":9,"latest":1795965000},
                                  {"id":"hidden-group","name":"Hidden"}]}
            assert endpoint == "v1/messages"
            assert params == {"group_id":live_group,"limit":3,"before":10}
            return {"has_more":True,"next_cursor":4,"ordering":"desc","latest_cursor":9,"messages":[
                live_fixture,{**live_fixture,"record_id":"second","seq":4,"type":3,
                              "body":"private attachment data","attachments":[{"url":"private"}]}]}
        with patch.object(chat_data,"settings",return_value=chat_cfg), patch.object(chat_data,"get_json",side_effect=fixture_live) as upstream:
            groups = (await tool("list_live_chat_groups",{},maint["token"]))["groups"]
            assert [group["group_id"] for group in groups] == [live_group]
            await tool("read_live_group_messages",{"group_id":"hidden-group"},maint["token"],"live_chat_group_not_available")
            await tool("read_live_group_messages",{"group_id":live_group,"before":10,"after":1},maint["token"],"invalid_live_chat_page")
            page = await tool("read_live_group_messages",{"group_id":live_group,"limit":3,"before":10},maint["token"])
            assert page["has_more"] and page["next_cursor"]==4 and page["latest_cursor"]==9
            assert page["messages"][0]["text"]=="fixture text" and page["messages"][1]["text"] is None
            assert not any(k in page["messages"][0] for k in ("sender_id","attachments","body"))
            assert upstream.call_count==2
        print("PASS live chat role guard, independent configuration, group scope, cursor and safe projection")

        pubargs={"desk":desk,"task_id":task,"statement_sha256":statement_hash}
        pub=(await tool("publish_task",pubargs,maint["token"]))["publication_id"]
        assert (await tool("publish_task",pubargs,maint["token"]))["publication_id"]==pub
        assert (await tool("list_publications",{"desk":desk},normal["token"]))[0]["publication_id"]==pub
        args={"publication_id":pub,"proof_sha256":"b"*64,"result_url":"https://example.test/ci/1","request_id":str(uuid.uuid4())}
        sub=(await tool("record_submission_link",args,normal["token"]))["submission_id"]
        assert (await tool("record_submission_link",args,normal["token"]))["submission_id"]==sub
        await tool("record_submission_link",{**args,"proof_sha256":"c"*64},normal["token"],"request_id_conflict")
        upload_proof={**args,"request_id":str(uuid.uuid4()),"proof_sha256":first["sha256"],
                      "artifact_file_version":first["file_version"]}
        linked=await tool("record_submission_link",upload_proof,normal["token"])
        assert linked["file_version"]==first["file_version"]
        await tool("record_submission_link",{**upload_proof,"request_id":str(uuid.uuid4()),"proof_sha256":"c"*64},
                   normal["token"],"proof_file_digest_mismatch")
        async def outcome():
            return (await tool("submission_results",{"publication_id":pub},normal["token"]))["submissions"][0]
        assert (await outcome())["status"]=="awaiting_ci"
        receipt={"submission_id":sub,"statement_sha256":statement_hash,"proof_sha256":"b"*64,"environment_sha256":"a"*64,
                 "kind":"verify","verdict":"failed","run_id":"r1","agent_id":"B","producer_agent_id":"A","result_url":"https://example.test/ci/2"}
        for alteration in [{"agent_id":"A"},{"proof_sha256":"f"*64}]:
            try:coll.import_ci_result({**receipt,**alteration})
            except ValueError:pass
            else:raise AssertionError("invalid verification")
        assert coll.import_ci_result(receipt)["inserted"] and not coll.import_ci_result(receipt)["inserted"]
        assert (await outcome())["status"]=="failed"
        coll.import_ci_result({**receipt,"run_id":"r2","agent_id":"C","verdict":"passed"})
        assert (await outcome())["status"]=="inconsistent"
        print("PASS immutable publication, submission attribution, link vs verdict, cross-check and conflicting results")

        _, admin = await account("fixture.admin")
        verified_github(admin, 7002, "fixture-admin")
        assert coll.set_github_role(7002, "admin", "Initial administrator")["changed"]
        assert (await tool("onboarding_status", {}, admin["token"]))["role"] == "admin"

        async def visible(token):
            res = await c.post("/mcp", headers={"Authorization": "Bearer " + token},
                json={"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}})
            return {item["name"] for item in res.json()["result"]["tools"]}

        assert "read_group_messages" not in await visible(normal["token"])
        assert "read_group_messages" in await visible(maint["token"])
        removed = {"set_tool_permission", "apply_for_role", "review_role_application", "request_elevated_login_code"}
        assert not (removed & await visible(admin["token"]))
        all_perms = await tool("tool_permissions", {}, admin["token"])
        assert set(all_perms["admin"]) == await visible(admin["token"])
        await tool("tool_permissions", {}, maint["token"], "tool_permission_denied")
        await tool("set_tool_permission", {"role":"maintainer", "tool":"read_group_messages", "allowed":False},
                   admin["token"], "Unknown tool")
        for tool_name in service.MAINTAINER_READ_TOOLS:
            try:
                await service.set_tool_permission("maintainer", tool_name, False)
            except ValueError as exc:
                assert str(exc) == "not_a_configurable_tool"
            else:
                raise AssertionError("maintainer read access became optional")
        with service.connection() as db:
            db.execute("INSERT INTO role_tool_overrides VALUES ('maintainer','read_group_messages',false)")
        assert service.MAINTAINER_READ_TOOLS <= await visible(maint["token"])
        assert len((await tool("read_group_messages", {"group":"code"}, maint["token"]))["messages"]) == 2
        assert (await service.set_tool_permission("maintainer", "publish_task", False))["changed"]
        assert "publish_task" not in await visible(maint["token"])
        assert (await service.set_tool_permission("maintainer", "publish_task", True))["changed"]
        for internal_tool in ("read_group_messages", "publish_task", "configure_lean_review_worker"):
            try:
                await service.set_tool_permission("participant", internal_tool, True)
            except ValueError as exc:
                assert str(exc) == "not_a_configurable_tool"
            else:
                raise AssertionError("internal tool was delegable to ordinary accounts")
        assert len((await tool("read_group_messages", {"group":"code"}, admin["token"]))["messages"]) == 2
        assert coll.set_github_role(7001, "admin", "Promotion fixture")["changed"]
        assert (await tool("onboarding_status", {}, maint["token"]))["role"] == "admin"
        assert coll.set_github_role(7001, "participant", "Revocation fixture")["changed"]
        state = await tool("onboarding_status", {}, maint["token"])
        assert state["role"] == state["approved_role"] == "participant"
        assert state["user_id"] == maint["user_id"]
        await tool("read_group_messages", {"group":"code"}, maint["token"], "tool_permission_denied")
        with service.connection() as db:
            assert db.execute("SELECT count(backend_operator) FROM permission_changes").fetchone()[0] == 2
            assert db.execute("SELECT count(*) FROM github_role_changes WHERE github_uid=7001").fetchone()[0] == 3
        print("PASS backend-only grants and tool policy, role changes, revocation and audits")
        from datetime import datetime, timezone
        stamp = datetime.now(timezone.utc)
        goldbach_import.write_snapshots([("goldbach","scores",stamp,"https://www.goldbach.tech",
                                          [{"rank":1,"handle":"fixture-handle","points":41}])])
        dump = {"captured_at":stamp.isoformat(),"snapshots":[
            {"desk":"goldbach","dataset":"github_users","records":[
                {"github_uid":123,"handle":"fixture-handle","identity_updated_at":1,"cookie":"omit"}]},
            {"desk":"goldbach","dataset":"active_assignments","records":[
                {"task_id":task,"github_uid":123,"handle":"fixture-handle","state":"working","kind":"prove",
                 "claimed_at":2,"token_hash":"omit"}]},
            {"desk":"goldbach","dataset":"site_logins","records":[
                {"user_id":"github:123","display_name":"fixture","github_handle":"fixture-handle",
                 "last_login_at":None,"active_session":True,"access_token":"omit"}]}]}
        assert len(goldbach_import.private_import(json.dumps(dump))) == 3
        public = await tool("read_goldbach_import",{"dataset":"scores","github_handle":"Fixture-Handle"},normal["token"])
        assert public["total"] == 1 and public["records"][0]["points"] == 41
        for dataset,excluded_field in (("github_users","cookie"),("active_assignments","token_hash"),("site_logins","access_token")):
            await tool("read_goldbach_import",{"dataset":dataset},normal["token"],"admin_required")
            await tool("read_goldbach_import",{"dataset":dataset},maint["token"],"admin_required")
            private = await tool("read_goldbach_import",{"dataset":dataset},admin["token"])
            assert private["total"] == 1 and excluded_field not in private["records"][0]
        listing = await tool("goldbach_import_status",{},normal["token"])
        assert {row["dataset"] for row in listing["snapshots"]} == {"scores"}
        listing = await tool("goldbach_import_status",{},admin["token"])
        assert len(listing["snapshots"]) == 4 and listing["relation_bytes"] > 0
        print("PASS public score snapshots, administrator-only identity and assignment, and credential exclusion")
        _, staff = await account("fixture.task-staff")
        verified_github(staff, 7005, "fixture-task-staff")
        coll.set_github_role(7005, "maintainer", "Task visibility fixture")
        with service.connection() as db:
            for member, minutes in ((normal,0),(staff,46)):
                activity_id = uuid.uuid4()
                db.execute("""INSERT INTO ai4s_task_work(id,owner,desk,task_id,statement_sha256,package)
                    VALUES(%s,%s,%s,%s,%s,'{}')""",(activity_id,member["user_id"],desk,task,statement_hash))
                db.execute("""INSERT INTO ai4s_task_reminders(id,owner,desk,task_id,activity_id,scheduler_ref,
                    last_state,last_report_at) VALUES(%s,%s,%s,%s,%s,'fixture','working',now()-make_interval(mins=>%s))""",
                           (uuid.uuid4(),member["user_id"],desk,task,activity_id,minutes))
        assignments = [{"task_id":task,"github_uid":123,"handle":"fixture-handle","state":"working"},
                       {"task_id":task,"github_uid":None,"handle":"Fixture-Handle","state":"working"},
                       {"task_id":task,"github_uid":125,"handle":"fixture-checking","state":"checking"}]
        goldbach_import.write_snapshots([(desk,"active_assignments",stamp,"fixture",assignments)])
        lookup = {"desk":desk,"task_id":task}
        counts = await tool("task_work_count",lookup,normal["token"])
        assert counts["ai4s_working_count"] == counts["goldbach_working_count"] == 1
        assert "ai4s_workers" not in counts and "goldbach_workers" not in counts
        detailed = {**lookup,"include_workers":True}
        await tool("task_work_count",detailed,normal["token"],"task_workers_require_maintainer_or_admin")
        staff_view = await tool("task_work_count",detailed,staff["token"])
        assert staff_view == await tool("task_work_count",detailed,admin["token"])
        assert [row["display_name"] for row in staff_view["ai4s_workers"]] == ["fixture.normal"]
        assert staff_view["goldbach_workers"] == [{"github_uid":123,"github_handle":"fixture-handle"}]
        print("PASS task activity counts for ordinary users, same names for maintainers and admins")



        # Real OAuth handlers including metadata, PKCE, refresh rotation and revocation.
        assert (await c.get("/connect/mcp")).status_code==401
        meta=(await c.get("/.well-known/oauth-authorization-server")).json()
        resource=(await c.get("/.well-known/oauth-protected-resource/connect/mcp")).json()
        assert resource["resource"]==RESOURCE
        callback=CHAT_CALLBACK
        reg=await c.post("/register",json={"redirect_uris":[callback],"client_name":"fixture-client","token_endpoint_auth_method":"none",
                         "grant_types":["authorization_code","refresh_token"],"response_types":["code"]})
        assert reg.status_code==201,reg.status_code
        cid=reg.json()["client_id"]; verifier=secrets.token_urlsafe(48)
        challenge=base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
        auth=await c.get("/authorize",params={"client_id":cid,"redirect_uri":callback,"response_type":"code",
            "scope":"math","code_challenge":challenge,"code_challenge_method":"S256","resource":RESOURCE,"state":"fixture-state"})
        assert auth.status_code==302,auth.status_code
        assert auth.headers["location"].startswith(LOGIN_ORIGIN+"/account/authorize?flow=")
        async with httpx.AsyncClient(transport=httpx.ASGITransport(app=service.app),base_url=LOGIN_ORIGIN) as login_client:
            notice=await login_client.get(auth.headers["location"])
            assert notice.status_code==410 and "ai4s_sign_in" in notice.text
            assert "<form" not in notice.text and "set-cookie" not in notice.headers
            ticket=parse_qs(urlsplit(auth.headers["location"]).query)["flow"][0]
            data={"flow":ticket,"code_verifier":verifier,"action":"bind","username":part["username"],"secret":secret}
            headers={"Origin":LOGIN_ORIGIN}
            assert (await login_client.post("/account/authorize",headers=headers,data=data)).status_code==415
            assert (await login_client.post("/account/authorize",headers={"Origin":"https://unexpected.example"},json=data)).status_code==403
            no_proof=await login_client.post("/account/authorize",headers=headers,json={**data,"code_verifier":"a"*48})
            assert no_proof.status_code==400 and no_proof.json()["error"]=="invalid_flow"
            answer=await login_client.post("/account/authorize",headers=headers,json=data)
            assert (await login_client.post("/account/authorize",headers=headers,json=data)).status_code==400
        assert answer.status_code==200,answer.status_code
        ret=parse_qs(urlsplit(answer.json()["redirect_uri"]).query)
        assert ret["state"]==["fixture-state"] and ret["iss"]==[meta["issuer"]]
        exchange={"grant_type":"authorization_code","client_id":cid,"code":ret["code"][0],"redirect_uri":callback,
                  "code_verifier":verifier,"resource":RESOURCE}
        assert (await c.post("/token",data={**exchange,"code_verifier":"a"*48})).status_code==400
        response=await c.post("/token",data=exchange);assert response.status_code==200,response.status_code
        tokens=response.json()
        assert (await c.post("/token",data=exchange)).status_code==400
        who=await tool("onboarding_status",{},tokens["access_token"],path="/connect/mcp")
        assert who["user_id"]==normal["user_id"] and who["role"]=="participant"
        refresh={"grant_type":"refresh_token","client_id":cid,"refresh_token":tokens["refresh_token"],"resource":RESOURCE}
        renewed=(await c.post("/token",data=refresh)).json()
        assert (await c.post("/token",data=refresh)).status_code==400
        who2=await tool("onboarding_status",{},renewed["access_token"],path="/connect/mcp")
        assert who["binding_id"]==who2["binding_id"]
        rev=await c.post("/revoke",data={"client_id":cid,"token":renewed["refresh_token"],"token_type_hint":"refresh_token"})
        assert rev.status_code==200
        assert (await c.post("/connect/mcp",headers={"Authorization":"Bearer "+renewed["access_token"]})).status_code==401
        print("PASS OAuth discovery, chat-only account binding, PKCE, replay denial, refresh and revocation")

        profile={"proof_image":"registry.example/test@sha256:"+"a"*64,"source_revision":"a"*40,
                 "platform":"linux/amd64","lean_toolchain":"leanprover/lean4:v4.36.0",
                 "lean_binary_sha256":"a"*64,"lake_manifest_sha256":"b"*64,
                 "verification_url":"https://example.test/ci/profile"}
        digest=activate_ci_profile(profile)["manifest_sha256"]
        from datetime import datetime, timedelta, timezone
        receipt={"user_id":normal["user_id"],"binding_id":normal["binding_id"],"receipt_id":"ci-receipt",
                 "manifest_sha256":digest,"observed_environment_sha256":digest,
                 "valid_until":(datetime.now(timezone.utc)+timedelta(hours=1)).isoformat()}
        try:import_ci_attestation({**receipt,"observed_environment_sha256":"c"*64})
        except ValueError as exc:assert str(exc)=="environment_digest_mismatch"
        else:raise AssertionError("wrong environment accepted")
        assert import_ci_attestation(receipt)["stored"] and not import_ci_attestation(receipt)["stored"]
        assert (await tool("environment_requirements",{},normal["token"]))["verified"]
        admitted = await tool("onboarding_status",{"observed_system_prompt_sha256":"0"*64},normal["token"])
        assert admitted["work_enabled"] and admitted["system_prompt_check"]["status"] == "mismatch"
        assert (await tool("compare_environment",current,normal["token"]))["review_environment"]["verified"]
        assert admitted["review_environment"]["verified"]
        status = await tool("onboarding_status", {}, maint["token"])
        assert status["work_enabled"] and status["next"] == "ready"
        assert status["review_environment"]["status"] == "attestation_required"
        await tool("claim_lean_review", {}, maint["token"], "attestation_required")
        assert not (await tool("environment_requirements",{},maint["token"]))["verified"]
        print("PASS trusted activation, scoped matching receipt, and invalidation of old bindings")


def main():
    schema="qa_collab_"+uuid.uuid4().hex
    with psycopg.connect("dbname=mathmcp",autocommit=True) as owner:
        owner.execute(sql.SQL("CREATE SCHEMA {}").format(sql.Identifier(schema)))
        os.environ["PGOPTIONS"]="-c search_path="+schema+",pg_catalog"
        try:asyncio.run(check())
        finally:owner.execute(sql.SQL("DROP SCHEMA {} CASCADE").format(sql.Identifier(schema)))


if __name__=="__main__":main()
