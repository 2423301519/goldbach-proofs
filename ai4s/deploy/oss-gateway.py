"""Host-only connection from AI4S to its private Alibaba OSS bucket."""

import hashlib
import json
import os
import re
import socketserver
import tempfile
from http.server import BaseHTTPRequestHandler
from pathlib import Path
from urllib.parse import parse_qs, urlsplit

import alibabacloud_oss_v2 as oss
from alibabacloud_oss_v2 import credentials

MAX_SIZE = 100 * 1024 * 1024
CHUNK_SIZE = 1024 * 1024
KEY = re.compile(
    r"/objects/(ai4s/(?:works/[1-9][0-9]{0,18}/[a-f0-9-]{36}"
    r"|web-reviews/[a-f0-9]{40}/(?:source|kproof)-[a-f0-9]{64}(?:/[0-9]{1,3})?"
    r"|registry/works/AW-[0-9]{6,19}\.json"
    r"|registry/files/AF-[0-9]{6,19}/[0-9]{3,10}\.json"
    r"|registry/pr/AW-[0-9]{6,19}/[a-f0-9]{64}/[a-f0-9]{40}\.json))"
)
SHA = re.compile(r"[a-f0-9]{64}")


def error_code(exc):
    cause = exc
    while callable(getattr(cause, "unwrap", None)) and cause.unwrap() is not None:
        cause = cause.unwrap()
    return getattr(cause, "code", None) or type(cause).__name__, getattr(cause, "status_code", None)


class Objects(BaseHTTPRequestHandler):
    def log_message(self, *args):
        return

    def headers_for(self, status, size, media):
        self.send_response(status)
        self.send_header("Content-Type", media)
        self.send_header("Content-Length", str(size))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def respond(self, status, data, media="application/json"):
        self.headers_for(status,len(data),media)
        self.wfile.write(data)

    def json(self, status, value):
        self.respond(status,json.dumps(value).encode())

    def do_PUT(self):
        path=urlsplit(self.path)
        found=KEY.fullmatch(path.path)
        declared=self.headers.get("Content-Length","")
        checksum=self.headers.get("x-ai4s-sha256","")
        if not found or path.query or not re.fullmatch(r"[1-9][0-9]{0,8}",declared) or not SHA.fullmatch(checksum):
            self.json(400,{"error":"invalid_object_request"})
            return
        size=int(declared)
        if size>MAX_SIZE:
            self.json(413,{"error":"object_too_large"})
            return
        try:
            with tempfile.TemporaryFile(dir=os.environ["STATE_DIRECTORY"]) as content:
                digest=hashlib.sha256()
                remaining=size
                while remaining:
                    chunk=self.rfile.read(min(CHUNK_SIZE,remaining))
                    if not chunk:
                        break
                    digest.update(chunk)
                    content.write(chunk)
                    remaining-=len(chunk)
                if remaining or digest.hexdigest()!=checksum:
                    self.json(400,{"error":"object_checksum_mismatch"})
                    return
                content.seek(0)
                self.store(found[1], content, size, checksum)
        except OSError:
            self.close_connection=True

    def store(self,key,content,size,checksum):
        client=self.server.oss
        try:
            try:
                previous=client.head_object(oss.HeadObjectRequest(bucket=self.server.bucket,key=key))
            except Exception as exc:
                code,status=error_code(exc)
                if code!="NoSuchKey" and status!=404:
                    raise
                previous=None
            if previous:
                if previous.content_length!=size or (previous.metadata or {}).get("sha256")!=checksum:
                    self.json(409,{"error":"object_key_conflict"})
                    return
                version=previous.version_id
            else:
                result=client.put_object(oss.PutObjectRequest(bucket=self.server.bucket,key=key,body=content,
                              content_type="application/octet-stream",metadata={"sha256":checksum},content_length=size))
                version=result.version_id
            if not version or version=="null":
                self.json(502,{"error":"object_version_missing"})
                return
        except Exception as exc:
            print("oss_write_error",error_code(exc),flush=True)
            self.json(502,{"error":"oss_write_failed"})
            return
        self.json(200,{"version_id":version})

    def do_GET(self):
        path=urlsplit(self.path)
        if path.path=="/healthz":
            self.json(200,{"ready":True,"provider":"alibaba_oss","region":REGION})
            return
        found=KEY.fullmatch(path.path)
        versions=parse_qs(path.query).get("version_id",[])
        if not found or len(versions)!=1 or not 1<=len(versions[0])<=512:
            self.json(400,{"error":"fixed_oss_version_required"})
            return
        try:
            result=self.server.oss.get_object(oss.GetObjectRequest(bucket=self.server.bucket,key=found[1],version_id=versions[0]))
        except Exception as exc:
            print("oss_read_error",error_code(exc),flush=True)
            self.json(502,{"error":"oss_read_failed"})
            return
        with result.body as stream:
            size=result.content_length
            if type(size) is not int or not 1 <= size <= MAX_SIZE:
                self.json(502,{"error":"oss_length_mismatch"})
                return
            self.headers_for(200,size,"application/octet-stream")
            try:
                remaining=size
                for chunk in stream.iter_bytes(chunk_size=CHUNK_SIZE):
                    remaining-=len(chunk)
                    if remaining<0:
                        self.close_connection=True
                        return
                    self.wfile.write(chunk)
            except Exception as exc:
                print("oss_read_interrupted",error_code(exc),flush=True)
                self.close_connection=True


class Server(socketserver.ThreadingUnixStreamServer):
    daemon_threads=True


def main():
    data=json.loads((Path(os.environ["CREDENTIALS_DIRECTORY"])/"oss").read_text())
    provider=credentials.StaticCredentialsProvider(data["access_key_id"],data["access_key_secret"])
    bucket = os.environ["AI4S_OSS_BUCKET"]
    region = os.environ["AI4S_OSS_REGION"]
    network=os.environ.get("AI4S_OSS_NETWORK","internal")
    if network not in ("internal","public"):
        raise ValueError("invalid_oss_network")
    config=oss.Config(region=region,use_internal_endpoint=network=="internal",credentials_provider=provider,
                      connect_timeout=4,readwrite_timeout=60,retry_max_attempts=1,enabled_redirect=False)
    endpoint=Path("/run/ai4s-oss/objects.sock")
    endpoint.unlink(missing_ok=True)
    with Server(str(endpoint),Objects) as service:
        service.bucket = bucket
        service.oss=oss.Client(config)
        endpoint.chmod(0o660)
        service.serve_forever()


if __name__=="__main__":
    main()
