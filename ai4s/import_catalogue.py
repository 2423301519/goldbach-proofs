import argparse
import hashlib
import json
import shutil
import sys
import tempfile
from datetime import datetime
from zipfile import ZipFile

import psycopg


def import_snapshot(path, *, enrich=False):
    with ZipFile(path) as archive:
        def read(name):
            return json.loads(archive.read(name))

        def optional(name):
            return read(name) if name in archive.NameToInfo else {}

        snapshot = read("snapshot.json")
        registries = read("repository/research/problems.json")
        registries["goldbach"] = read("repository/research/gaps.json")
        rows = []
        for desk in snapshot["desks"]:
            data = read(f"catalogue/{desk}.json")
            manifest = data["manifest"]
            wire = json.dumps(manifest, separators=(",", ":")).encode()
            if hashlib.sha256(wire).hexdigest() != data["manifest_sha256"]:
                raise ValueError(f"Invalid manifest for {desk}")
            source = {g["id"]: g for g in registries[desk]["gaps"]}
            titles = optional(f"titles/{desk}.json")
            details = optional(f"statements/{desk}.json")
            proved = set(data["proved"])
            for index, (task_id, generated, digest) in enumerate(manifest):
                item = source.get(task_id, {})
                bodies = (details.get(task_id), item.get("statement"))
                body = next((candidate for candidate in bodies if isinstance(candidate, str) and candidate
                             and hashlib.sha256(candidate.encode()).hexdigest() == digest), None)
                title = titles.get(task_id) or (item.get("plain_statement", {}).get("zh") if body else None)
                rows.append((desk, task_id, digest, body, title, index in proved))
    if not rows:
        raise ValueError("Empty catalogue snapshot")
    captured = datetime.fromisoformat(snapshot["captured_at"])
    if captured.tzinfo is None:
        raise ValueError("Catalogue snapshot timestamp must have a timezone")
    with psycopg.connect("dbname=mathmcp") as db:
        db.execute("SELECT pg_advisory_xact_lock(112349865)")
        if enrich:
            with db.cursor() as cursor:
                cursor.executemany("""UPDATE catalogue_tasks SET statement=coalesce(statement,%s),title=coalesce(title,%s)
                    WHERE desk=%s AND task_id=%s AND statement_hash=%s AND statement IS NULL""",
                    [(body,title,desk,task,digest) for desk,task,digest,body,title,_ in rows if body])
                print(f"Filled {cursor.rowcount} missing statements that match the current task hashes")
            return
        current = db.execute("SELECT captured_at FROM catalogue_source WHERE id=1").fetchone()
        if current and current[0] > captured:
            raise ValueError("Catalogue snapshot is older than the current catalogue")
        preserved = {(desk, task, digest): (body, title) for desk, task, digest, body, title in db.execute(
            "SELECT desk,task_id,statement_hash,statement,title FROM catalogue_tasks")}
        merged = []
        for desk, task, digest, body, title, proved in rows:
            old_body, old_title = preserved.get((desk, task, digest), (None, None))
            merged.append((desk, task, digest, body or old_body, title or old_title, proved))
        rows = merged
        db.execute("DELETE FROM catalogue_tasks")
        with db.cursor().copy("COPY catalogue_tasks FROM STDIN") as writer:
            for row in rows:
                writer.write_row(row)
        db.execute("""INSERT INTO catalogue_source VALUES (1,%s,%s)
                      ON CONFLICT (id) DO UPDATE SET captured_at=excluded.captured_at,
                      source_commit=excluded.source_commit""",
                   (captured, snapshot["source_commit"]))
    print(f"Indexed {len(rows)} tasks with {sum(bool(r[3]) for r in rows)} verified statement hashes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Import a verified Goldbach public catalogue snapshot.")
    parser.add_argument("snapshot")
    parser.add_argument("--enrich", action="store_true", help="Fill missing statements for the same current task hashes.")
    args = parser.parse_args()
    if args.snapshot == "-":
        with tempfile.TemporaryFile() as source:
            shutil.copyfileobj(sys.stdin.buffer, source)
            source.seek(0)
            import_snapshot(source, enrich=args.enrich)
    else:
        import_snapshot(args.snapshot,enrich=args.enrich)
