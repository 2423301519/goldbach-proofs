"""Internal CLI. Run as the service OS account over the administrative SSH connection."""
import argparse
import json
import sys
import httpx

from collaboration import connection, import_ci_result, import_messages, set_github_role
from integrations import activate_ci_profile, import_ci_attestation, import_ci_index, sync_qunxu_group


def main():
    parser=argparse.ArgumentParser()
    cmds=parser.add_subparsers(dest="action",required=True)
    grant = cmds.add_parser("grant-github-role")
    grant.add_argument("github_uid", type=int)
    grant.add_argument("role", choices=("admin", "maintainer"))
    grant.add_argument("--reason", required=True)
    revoke = cmds.add_parser("revoke-github-role")
    revoke.add_argument("github_uid", type=int)
    revoke.add_argument("--reason", required=True)
    cmds.add_parser("list-github-roles")
    policy = cmds.add_parser("set-tool-permission")
    policy.add_argument("role", choices=("maintainer", "participant"))
    policy.add_argument("tool")
    policy.add_argument("decision", choices=("allow", "deny"))
    cmds.add_parser("import-messages").add_argument("group")
    cmds.add_parser("import-ci-result")
    cmds.add_parser("import-ci-index")
    cmds.add_parser("activate-ci-profile")
    cmds.add_parser("import-ci-attestation")
    cmds.add_parser("sync-qunxu-group")
    cmds.add_parser("sync-goldbach")
    cmds.add_parser("sync-number-registry")
    args = parser.parse_args()
    if args.action in ("grant-github-role", "revoke-github-role"):
        role = args.role if args.action == "grant-github-role" else "participant"
        try:
            print(json.dumps(set_github_role(args.github_uid, role, args.reason)))
        except ValueError as exc:
            parser.exit(1, f"{exc}\n")
    elif args.action == "list-github-roles":
        with connection() as db:
            roles = db.execute("""SELECT g.github_uid,l.handle,g.role FROM github_role_grants g
                JOIN goldbach_links l ON l.github_uid=g.github_uid ORDER BY g.github_uid""").fetchall()
        print(json.dumps([dict(zip(("github_uid", "handle", "role"), row)) for row in roles]))
    elif args.action == "set-tool-permission":
        from asyncio import run
        from service import set_tool_permission

        try:
            print(json.dumps(run(set_tool_permission(args.role, args.tool, args.decision == "allow"))))
        except ValueError as exc:
            parser.exit(1, f"{exc}\n")
    elif args.action=="import-messages":
        records=(json.loads(line) for line in sys.stdin if line.strip())
        print(json.dumps(import_messages(args.group,records)))
    elif args.action=="import-ci-result":
        print(json.dumps(import_ci_result(json.load(sys.stdin))))
    elif args.action=="import-ci-index":
        print(json.dumps(import_ci_index(json.load(sys.stdin))))
    elif args.action=="activate-ci-profile":
        print(json.dumps(activate_ci_profile(json.load(sys.stdin))))
    elif args.action=="import-ci-attestation":
        print(json.dumps(import_ci_attestation(json.load(sys.stdin))))
    elif args.action=="sync-qunxu-group":
        try:
            print(json.dumps(sync_qunxu_group()))
        except (KeyError, OSError, TypeError, ValueError, httpx.HTTPError):
            parser.exit(1, "qunxu_sync_failed\n")
    elif args.action=="sync-number-registry":
        from artifacts import sync_number_registry

        result = sync_number_registry()
        print(json.dumps(result))
        if result["failed"]:
            sys.exit(1)
    elif args.action=="sync-goldbach":
        import goldbach
        import lean_review

        accepted = {}
        print(json.dumps(lean_review.sync_main_ci()))
        print(json.dumps(goldbach.sync_pending(accepted)))
        if accepted:
            from asyncio import run
            from service import refresh_accepted_member_scores
            print(json.dumps(run(refresh_accepted_member_scores(accepted))))


if __name__=="__main__":
    main()
