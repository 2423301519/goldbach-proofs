"""AI4S account sign-in for the local MCP client and its OAuth token lifecycle."""
import base64
import hashlib
import os
import re
import secrets
from urllib.parse import urlsplit

from mcp.server.auth.provider import (
    AccessToken, AuthorizationCode, AuthorizationParams, AuthorizeError, RefreshToken,
    RegistrationError, TokenError, construct_redirect_uri,
)
from mcp.server.auth.routes import create_auth_routes, create_protected_resource_routes
from mcp.server.auth.settings import ClientRegistrationOptions, RevocationOptions
from mcp.shared.auth import OAuthClientInformationFull, OAuthToken
from psycopg.types.json import Jsonb
from pydantic import AnyHttpUrl
from starlette.concurrency import run_in_threadpool
from starlette.responses import JSONResponse, PlainTextResponse, Response
from starlette.routing import Route

from collaboration import connection, digest

PRODUCT_NAME = "AI4S"
ISSUER = os.environ.get("MATH_MCP_ISSUER","http://127.0.0.1:18765").rstrip("/")
origin = urlsplit(ISSUER)
if origin.path or origin.query or origin.fragment or origin.username or origin.password or not origin.hostname:
    raise ValueError("invalid_issuer_origin")
if origin.scheme != "https" and not (origin.scheme=="http" and origin.hostname in ("127.0.0.1","localhost","::1")):
    raise ValueError("public_issuer_requires_https")
LOGIN_ORIGIN = os.environ.get("MATH_MCP_LOGIN_ORIGIN") or ISSUER
LOGIN_ORIGIN = LOGIN_ORIGIN.rstrip("/")
if LOGIN_ORIGIN != ISSUER:
    login_origin = urlsplit(LOGIN_ORIGIN)
    if (login_origin.scheme != "https" or not login_origin.hostname or login_origin.path
            or login_origin.query or login_origin.fragment or login_origin.username is not None
            or login_origin.password is not None or login_origin.netloc != login_origin.hostname):
        raise ValueError("account_login_requires_https_origin")
RESOURCE = ISSUER + "/connect/mcp"
CHAT_CALLBACK = "http://127.0.0.1:49152/ai4s-callback"
HEADERS = {"Cache-Control":"no-store","Referrer-Policy":"no-referrer","X-Frame-Options":"DENY",
           "Content-Security-Policy":"default-src 'none'; frame-ancestors 'none'"}


class Provider:
    async def register_client(self, client_info):
        # Native client keeps its PKCE verifier. Only loopback callbacks are supported for the pilot.
        if client_info.token_endpoint_auth_method!="none":
            raise RegistrationError("invalid_client_metadata","use a public native client")
        for uri in client_info.redirect_uris:
            dest=urlsplit(str(uri))
            if dest.scheme!="http" or dest.hostname not in ("127.0.0.1","localhost","::1") or dest.username or dest.password or dest.fragment:
                raise RegistrationError("invalid_redirect_uri","loopback native callback required")
        with connection() as db:
            db.execute("INSERT INTO oauth_clients VALUES (%s,%s)",
                       (client_info.client_id,Jsonb(client_info.model_dump(mode="json"))))

    async def get_client(self, client_id):
        with connection() as db:
            row=db.execute("SELECT metadata FROM oauth_clients WHERE id=%s",(client_id,)).fetchone()
        return OAuthClientInformationFull.model_validate(row[0]) if row else None

    async def authorize(self, client, params):
        if params.resource!=RESOURCE:
            raise AuthorizeError("invalid_request","resource must be the published MCP endpoint")
        ticket=secrets.token_urlsafe(32)
        with connection() as db:
            db.execute("DELETE FROM oauth_flows WHERE expires_at<=now()")
            db.execute("INSERT INTO oauth_flows(ticket,client_id,params) VALUES (%s,%s,%s)",
                       (digest(ticket),client.client_id,Jsonb(params.model_dump(mode="json"))))
        return LOGIN_ORIGIN+"/account/authorize?flow="+ticket

    async def load_authorization_code(self, client, authorization_code):
        with connection() as db:
            row=db.execute("""SELECT params,extract(epoch FROM expires_at),binding_id FROM oauth_flows
                 WHERE code=%s AND client_id=%s AND expires_at>now()""",(digest(authorization_code),client.client_id)).fetchone()
        if not row:return None
        params=AuthorizationParams.model_validate(row[0])
        return AuthorizationCode(code=authorization_code,client_id=client.client_id,expires_at=float(row[1]),
            redirect_uri=params.redirect_uri,redirect_uri_provided_explicitly=params.redirect_uri_provided_explicitly,
            scopes=["math"],code_challenge=params.code_challenge,resource=RESOURCE,subject=str(row[2]))

    def tokens(self, db, bid, client_id):
        access,refresh=secrets.token_urlsafe(48),secrets.token_urlsafe(48)
        updated=db.execute("""UPDATE bindings SET token_digest=%s,expires_at=now()+interval '1 hour'
            WHERE id=%s AND revoked_at IS NULL RETURNING id""",(digest(access),bid)).fetchone()
        if not updated:raise TokenError("invalid_grant","binding revoked")
        db.execute("""INSERT INTO oauth_refresh(binding_id,client_id,digest) VALUES (%s,%s,%s)
              ON CONFLICT(binding_id) DO UPDATE SET digest=excluded.digest""",(bid,client_id,digest(refresh)))
        return OAuthToken(access_token=access,refresh_token=refresh,expires_in=3600,scope="math")

    async def exchange_authorization_code(self, client, authorization_code):
        with connection() as db:
            row=db.execute("""DELETE FROM oauth_flows WHERE code=%s AND client_id=%s AND expires_at>now()
              RETURNING binding_id""",(digest(authorization_code.code),client.client_id)).fetchone()
            if not row:raise TokenError("invalid_grant","code expired or consumed")
            return self.tokens(db,row[0],client.client_id)

    async def load_refresh_token(self, client, refresh_token):
        with connection() as db:
            row=db.execute("""SELECT extract(epoch FROM r.expires_at),b.participant_id FROM oauth_refresh r
                JOIN bindings b ON b.id=r.binding_id WHERE r.client_id=%s AND r.digest=%s
                AND r.expires_at>now() AND b.revoked_at IS NULL""",(client.client_id,digest(refresh_token))).fetchone()
        if not row:return None
        return RefreshToken(token=refresh_token,client_id=client.client_id,scopes=["math"],expires_at=int(row[0]),
                            subject=str(row[1]),resource=RESOURCE)

    async def exchange_refresh_token(self, client, refresh_token, scopes):
        with connection() as db:
            row=db.execute("""SELECT binding_id FROM oauth_refresh WHERE client_id=%s AND digest=%s
                 AND expires_at>now() FOR UPDATE""",(client.client_id,digest(refresh_token.token))).fetchone()
            if not row or set(scopes)!={"math"}:raise TokenError("invalid_grant","invalid refresh token or scope")
            return self.tokens(db,row[0],client.client_id)

    async def load_access_token(self, token):
        with connection() as db:
            row=db.execute("""SELECT r.client_id,extract(epoch FROM b.expires_at),b.participant_id
                FROM bindings b JOIN oauth_refresh r ON r.binding_id=b.id
                WHERE b.token_digest=%s AND b.expires_at>now() AND b.revoked_at IS NULL""",(digest(token),)).fetchone()
        if not row:return None
        return AccessToken(token=token,client_id=row[0],scopes=["math"],expires_at=int(row[1]),resource=RESOURCE,subject=str(row[2]))

    async def revoke_token(self, token):
        with connection() as db:
            db.execute("""UPDATE bindings SET revoked_at=now() FROM oauth_refresh r
                 WHERE r.binding_id=bindings.id AND r.client_id=%s AND (r.digest=%s OR bindings.token_digest=%s)""",
                       (token.client_id,digest(token.token),digest(token.token)))


provider=Provider()


def consent(action, username, secret, ticket, verifier, account_action):
    challenge=base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
    with connection() as db:
        row=db.execute("""SELECT f.client_id,f.params,c.metadata FROM oauth_flows f JOIN oauth_clients c ON c.id=f.client_id
                 WHERE f.ticket=%s AND f.code IS NULL AND f.expires_at>now() FOR UPDATE OF f""",(digest(ticket),)).fetchone()
        if not row:
            return {"error":"invalid_flow"},400
        client,params,meta=row
        if (params["redirect_uri"] != CHAT_CALLBACK
                or not secrets.compare_digest(challenge,params["code_challenge"])):
            return {"error":"invalid_flow"},400
        agent=(meta.get("client_name") or client)[:100]
        if action=="register":
            result,status=account_action("register",username,secret,agent)
            if status!=201:
                return result,status
        bound,status=account_action("bind",username,secret,agent)
        if status!=201:
            return bound,status
        code=secrets.token_urlsafe(32)
        db.execute("""UPDATE oauth_flows SET code=%s,binding_id=%s,expires_at=now()+interval '2 minutes'
                      WHERE ticket=%s""",(digest(code),bound["binding_id"],digest(ticket)))
        redirect=construct_redirect_uri(params["redirect_uri"],code=code,state=params.get("state"),
                                        iss=str(AnyHttpUrl(ISSUER)))
        return {"redirect_uri":redirect},200


def login_routes(account_action):
    async def chat_authorize(request):
        if request.method=="GET":
            return PlainTextResponse(
                "请回到 AI 对话，加载 AI4S 本地 MCP 客户端，再调用 ai4s_sign_in。"
                "客户端下载：https://ai4s.dwknowledge.cloud/connect/mcp-client.py",
                status_code=410,headers=HEADERS)
        if request.headers.get("origin") != LOGIN_ORIGIN:
            return JSONResponse({"error":"invalid_origin"},status_code=403,headers=HEADERS)
        if request.headers.get("content-type","").split(";",1)[0].strip().lower() != "application/json":
            return JSONResponse({"error":"json_required"},status_code=415,headers=HEADERS)
        try:
            payload=await request.json()
            if not isinstance(payload,dict):
                raise ValueError()
            action,username,secret,ticket,verifier=(
                payload.get(key) for key in ("action","username","secret","flow","code_verifier")
            )
            if (any(not isinstance(value,str) for value in (action,username,secret,ticket,verifier))
                    or action not in ("bind","register") or not re.fullmatch(r"[A-Za-z0-9_-]{43}",ticket)
                    or not re.fullmatch(r"[A-Za-z0-9._~-]{43,128}",verifier)):
                raise ValueError()
        except (ValueError,UnicodeError):
            return JSONResponse({"error":"invalid_request"},status_code=400,headers=HEADERS)
        result,status=await run_in_threadpool(consent,action,username,secret,ticket,verifier,account_action)
        return JSONResponse(result,status_code=status,headers=HEADERS)

    async def revoke_native(request):
        # This deployment registers native public clients only. Their revocation request has no secret.
        form = await request.form()
        cid, token = form.get("client_id", ""), form.get("token", "")
        client = await provider.get_client(cid)
        if not client or client.token_endpoint_auth_method != "none":
            return JSONResponse({"error":"invalid_client"},status_code=401,headers=HEADERS)
        if not token:
            return JSONResponse({"error":"invalid_request"},status_code=400,headers=HEADERS)
        entry = await provider.load_refresh_token(client, token) or await provider.load_access_token(token)
        if entry and entry.client_id == client.client_id:
            await provider.revoke_token(entry)
        return Response(status_code=200,headers=HEADERS)

    sdk_routes=create_auth_routes(provider,AnyHttpUrl(ISSUER),client_registration_options=ClientRegistrationOptions(
        enabled=True,valid_scopes=["math"],default_scopes=["math"]),revocation_options=RevocationOptions(enabled=True))
    return [
        Route("/revoke",revoke_native,methods=["POST"]),
        *[route for route in sdk_routes if route.path!="/revoke"],
        *create_protected_resource_routes(AnyHttpUrl(RESOURCE),[AnyHttpUrl(ISSUER)],["math"],PRODUCT_NAME),
        Route("/account/authorize",chat_authorize,methods=["GET","POST"]),
    ]


def unauthorized():
    return JSONResponse({"error":"authentication_required"},status_code=401,headers={
        "WWW-Authenticate":f'Bearer resource_metadata="{ISSUER}/.well-known/oauth-protected-resource/connect/mcp", scope="math"',
        "Cache-Control":"no-store"})
