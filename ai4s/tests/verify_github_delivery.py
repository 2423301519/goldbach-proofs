"""Exercise GitHub delivery against a disposable, preinitialized AI4S database and a fake GitHub."""
import os
import sys
import uuid
from pathlib import Path
from unittest.mock import patch

import httpx
from cryptography.fernet import Fernet

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import github_delivery as gh

def verify():
    owner, binding = uuid.uuid4(),uuid.uuid4()
    base, head = "b"*40, "a"*40
    repo = "2423301519/ai4s"
    seen, refs, prs, issues = [], {}, [], []
    actor = {"id":125,"login":"member"}

    def respond(req):
        import json
        path = req.url.path
        data = json.loads(req.content) if req.content and req.headers.get("content-type")=="application/json" else {}
        seen.append((req.method,path))
        code, payload = 200, {}
        if path.endswith("/device/code"):
            payload = {"device_code":"example","user_code":"TEST","expires_in":900,"interval":5}
        elif path.endswith("/access_token"):
            payload = {"access_token":"example"}
        elif path=="/user":
            payload = actor
        elif path.endswith("/git/ref/heads/main"):
            payload = {"object":{"sha":base}}
        elif path.endswith("/git/refs"):
            refs[data["ref"].removeprefix("refs/heads/")]=base
            payload={"object":{"sha":base}}
        elif "/git/ref/heads/" in path:
            branch=path.split("/git/ref/heads/")[1]
            code,payload=(200,{"object":{"sha":refs[branch]}}) if branch in refs else (404,{})
        elif path=="/graphql":
            commit=data["variables"]["input"]
            assert commit["expectedHeadOid"]==base
            refs[commit["branch"]["branchName"]]=head
            payload={"data":{"createCommitOnBranch":{"commit":{"oid":head}}}}
        elif path.endswith("/pulls") and req.method=="GET":
            payload=prs
        elif path.endswith("/pulls"):
            assert data["draft"] is True
            payload={"draft":True,"number":12,"head":{"sha":head,"repo":{"full_name":repo}},
                     "html_url":f"https://github.com/{repo}/pull/12"}
            prs.append(payload)
        elif path.endswith("/issues") and req.method=="POST":
            payload={"number":2,"html_url":f"https://github.com/{repo}/issues/2","user":actor,"body":data["body"]}
            issues.append(payload)
        elif path.endswith("/issues/2"):
            payload=issues[0]
        elif path.endswith("/issues/2/comments"):
            payload={"html_url":f"https://github.com/{repo}/issues/2#issuecomment-1"}
        elif path=="/repos/"+repo:
            payload={"id":100,"default_branch":"main"}
        else:
            raise AssertionError((req.method,path))
        return httpx.Response(code,json=payload)

    from collaboration import new_binding
    with gh.connection() as db:
        db.execute("INSERT INTO participants VALUES (%s,%s,'test')",(owner,str(owner)))
        binding=uuid.UUID(new_binding(db,owner,"test")["binding_id"])
        db.execute("INSERT INTO goldbach_links VALUES (%s,125,'member','test',9999999999)",(owner,))
        db.execute("INSERT INTO github_verified_bindings VALUES (%s,125)",(binding,))
        work=db.execute("""INSERT INTO ai4s_works (owner_id,title,summary,request_id,project_id)
            VALUES (%s,'test','',%s,'ai4s-platform') RETURNING number""",(owner,uuid.uuid4())).fetchone()[0]
    real_client=httpx.Client
    with (patch.dict(os.environ,AI4S_GITHUB_CLIENT_ID="test",AI4S_PLATFORM_REPO=repo),
          patch.object(gh,"box",return_value=Fernet(Fernet.generate_key())),
          patch.object(httpx,"Client",side_effect=lambda **kw: real_client(transport=httpx.MockTransport(respond),**kw)),
          patch.object(gh.artifacts,"publish_number",return_value=None)):
        assert gh.authorize(owner,binding,False)["state"]=="authorize_on_github"
        assert gh.authorize(owner,binding,True)["state"]=="pending"
        with gh.connection() as db:
            db.execute("UPDATE github_delivery_grants SET next_poll=now() WHERE binding_id=%s",(binding,))
        assert gh.authorize(owner,binding,True)["state"]=="authorized"
        args=[owner,binding,gh.artifacts.work_label(work),uuid.uuid4(),"Change",base,{"hello.txt":"测试"},False]
        pr=gh.deliver(*args)
        assert gh.deliver(*args)==pr and len(prs)==1 and pr["revision"]==head
        args[4]="Conflict"
        try:
            gh.deliver(*args)
        except ValueError as e:
            assert str(e)=="request_id_conflict"
        else:
            raise AssertionError("changed request replay accepted")
        req=uuid.uuid4()
        receipt=gh.bug_report(owner,binding,req,"Bug","public report",0)
        assert receipt==gh.bug_report(owner,binding,req,"Bug","public report",0) and len(issues)==1
        assert gh.bug_report(owner,binding,uuid.uuid4(),"","followup",2)["issue_number"]==2
    print("Device authorization, draft PR, AW linkage, replay, conflict, issue and comment passed")

if __name__=="__main__":
    if os.environ.get("AI4S_DISPOSABLE_TEST_DB")!="1":
        raise SystemExit("Set AI4S_DISPOSABLE_TEST_DB=1 in a disposable PostgreSQL cluster")
    verify()
