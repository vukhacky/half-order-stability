#!/usr/bin/env python3
"""Verify published sources, or compile their local import closure from source.

This script does not import historical project object files. `--check-sources`
and `--dry-run` are file/dependency checks, not Lean proof verification.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import hashlib
import heapq
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time


LEAN_VERSION = "4.19.0"
MATHLIB_REVISION = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
EXTERNAL_PREFIXES = {
    "Init", "Std", "Lean", "Mathlib", "Aesop", "Batteries", "Qq",
    "Plausible", "ProofWidgets", "LeanSearchClient", "ImportGraph", "Cli",
}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
COMMENT_MARKER = re.compile(r"/-|-/")
BODY_COMMANDS = {
    "abbrev", "axiom", "builtin_initialize", "class", "constant", "def",
    "deriving", "end", "example", "export", "infix", "infixl", "infixr",
    "initialize", "instance", "lemma", "local", "macro", "macro_rules",
    "mutual", "namespace", "noncomputable", "notation", "opaque", "open",
    "postfix", "prefix", "private", "protected", "scoped", "section",
    "set_option", "structure", "syntax", "theorem", "universe", "universes",
    "unsafe", "variable", "variables", "elab", "elab_rules", "attribute",
    "declare_syntax_cat", "include", "omit",
}
FLAGS = ["-j1", "-s131072", "-D", "Elab.async=false", "-D", "exponentiation.threshold=4096"]


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def safe_path(root: Path, relative: str) -> Path:
    """Resolve a canonical distribution path without following symbolic links."""
    if not isinstance(relative, str):
        raise ValueError("Distribution paths must be strings")
    path = PurePosixPath(relative)
    if path.is_absolute() or not path.parts or any(part in {".", ".."} for part in path.parts):
        raise ValueError(f"Invalid distribution path: {relative!r}")
    if str(path) != relative or "\\" in relative:
        raise ValueError(f"Noncanonical distribution path: {relative!r}")
    target = root.joinpath(*path.parts)
    if not target.resolve().is_relative_to(root):
        raise ValueError(f"Distribution path leaves project: {relative}")
    current = root
    for part in path.parts:
        current /= part
        if current.is_symlink():
            raise ValueError(f"Symbolic link in distribution path: {relative}")
    return target


def unique_json(text: str) -> object:
    def object_pairs(pairs):
        result = {}
        for name, value in pairs:
            if name in result:
                raise ValueError(f"Duplicate JSON key: {name}")
            result[name] = value
        return result
    return json.loads(text, object_pairs_hook=object_pairs)


def validate_file_record(record: dict) -> None:
    if not isinstance(record, dict) or not isinstance(record.get("path"), str):
        raise ValueError("Invalid distribution file record")
    size = record.get("size")
    digest = record.get("sha256")
    if not isinstance(size, int) or isinstance(size, bool) or size < 0:
        raise ValueError(f"Invalid byte size for {record['path']}")
    if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise ValueError(f"Invalid SHA-256 for {record['path']}")


def module_path(module: str) -> Path:
    if not MODULE.fullmatch(module):
        raise ValueError(f"Unsupported module name: {module!r}")
    return Path(*module.split(".")).with_suffix(".lean")


def imports(text: str) -> list[str]:
    """Parse the import header used by Lean 4.19, including nested comments.

    Multiple module names and continued import lines are accepted. An unknown
    bare header word is conservatively treated as an import: a missing source
    then causes an error rather than silently dropping a dependency. Escaped
    identifiers are deliberately rejected (none occur in this distribution).
    """
    offset, size = 0, len(text)

    def skip() -> None:
        nonlocal offset
        while offset < size:
            if text[offset].isspace() or text[offset] == "\ufeff":
                offset += 1
            elif text.startswith("--", offset):
                newline = text.find("\n", offset + 2)
                offset = size if newline < 0 else newline + 1
            elif text.startswith("/-", offset):
                depth = 1
                offset += 2
                while depth:
                    match = COMMENT_MARKER.search(text, offset)
                    if match is None:
                        raise ValueError("Unterminated block comment in import header")
                    marker = match.group()
                    offset = match.end()
                    depth += 1 if marker == "/-" else -1
            else:
                return

    result: list[str] = []
    in_import = False
    expect_module = False
    while True:
        skip()
        if offset == size:
            break
        if text[offset] == "«":
            raise ValueError("Escaped module identifier in import header is not supported")
        match = MODULE.match(text, offset)
        if match is None:
            break
        word = match.group()
        if word == "prelude" and not result and not in_import:
            offset = match.end()
            continue
        if word == "import":
            if expect_module:
                raise ValueError("Empty import command")
            in_import = expect_module = True
            offset = match.end()
            continue
        if not in_import or word in BODY_COMMANDS:
            break
        result.append(word)
        expect_module = False
        offset = match.end()
    if expect_module:
        raise ValueError("Empty import command")
    return list(dict.fromkeys(result))


def read_manifest(root: Path, manifest_path: Path) -> tuple[dict, Path]:
    manifest = unique_json(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(manifest, dict):
        raise ValueError("The source manifest must be a JSON object")
    source_root = (root / manifest.get("source_root", ".")).resolve()
    if not source_root.is_relative_to(root):
        raise ValueError("source_root must remain inside the project")
    if "hash_files" in manifest:
        if "source_sha256" in manifest:
            raise ValueError("Use either hash_files or source_sha256, not both")
        records = manifest["hash_files"]
        if not isinstance(records, list) or not records:
            raise ValueError("hash_files must be a nonempty list")
        hashes = {}
        seen_paths = set()
        for record in records:
            validate_file_record(record)
            path = safe_path(root, record["path"])
            if path in seen_paths:
                raise ValueError(f"Repeated source hash file: {record['path']}")
            seen_paths.add(path)
            if not path.is_file():
                raise ValueError(f"Source hash file is not a regular file: {record['path']}")
            if path.stat().st_size != record["size"]:
                raise ValueError(f"Source hash file size/hash mismatch: {record['path']}")
            with path.open("rb") as stream:
                data = stream.read(record["size"] + 1)
            if len(data) != record["size"] or hashlib.sha256(data).hexdigest() != record["sha256"]:
                raise ValueError(f"Source hash file size/hash mismatch: {record['path']}")
            shard = unique_json(data.decode("utf-8"))
            if not isinstance(shard, dict) or not shard:
                raise ValueError(f"Source hash file must be a nonempty JSON object: {record['path']}")
            for name, digest in shard.items():
                if name in hashes:
                    raise ValueError(f"Duplicate source module across hash files: {name}")
                hashes[name] = digest
        # Callers use the same in-memory representation for both formats.
        manifest["source_sha256"] = hashes
    else:
        hashes = manifest.get("source_sha256")
    if not isinstance(hashes, dict) or not hashes:
        raise ValueError("Empty source manifest")
    for name, digest in hashes.items():
        module_path(name)
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid source digest for {name}")
    if "module_count" in manifest and manifest["module_count"] != len(hashes):
        raise ValueError("Source manifest module_count does not match its hashes")
    return manifest, source_root


def graph(root: Path, hashes: dict[str, str], targets: list[str]) -> tuple[dict, list[str], set[str]]:
    nodes: dict[str, dict] = {}
    external: set[str] = set()
    pending = list(targets)
    while pending:
        module = pending.pop()
        if module in nodes:
            continue
        if module not in hashes:
            raise ValueError(f"Local module is absent from the source manifest: {module}")
        path = root / module_path(module)
        if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(root):
            raise ValueError(f"Missing or invalid source: {path}; run unpack.py first")
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if digest != hashes[module]:
            raise ValueError(f"Source hash mismatch: {module}")
        local_imports = []
        for child in imports(data.decode("utf-8")):
            if child in hashes:
                local_imports.append(child)
                pending.append(child)
            elif child.split(".")[0] in EXTERNAL_PREFIXES:
                external.add(child)
            else:
                raise ValueError(f"Unresolved local import in {module}: {child}")
        nodes[module] = {"path": path, "sha256": digest, "imports": local_imports}
    reverse: dict[str, list[str]] = {name: [] for name in nodes}
    degree = {name: len(node["imports"]) for name, node in nodes.items()}
    for name, node in nodes.items():
        for child in node["imports"]:
            reverse[child].append(name)
    ready = [name for name, count in degree.items() if count == 0]
    heapq.heapify(ready)
    order = []
    while ready:
        name = heapq.heappop(ready)
        order.append(name)
        for parent in reverse[name]:
            degree[parent] -= 1
            if degree[parent] == 0:
                heapq.heappush(ready, parent)
    if len(order) != len(nodes):
        raise ValueError("Cycle in local imports: " + ", ".join(name for name, d in degree.items() if d))
    return nodes, order, external


def command(argv: list[str], cwd: Path) -> str:
    return subprocess.check_output(argv, cwd=cwd, text=True).strip()


def dependency_environment(root: Path, lean: str) -> tuple[dict, str, str, str]:
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain != f"leanprover/lean4:v{LEAN_VERSION}":
        raise ValueError(f"Unexpected lean-toolchain: {toolchain}")
    version = command([lean, "--version"], root)
    if not re.search(r"\bversion 4\.19\.0(?:\s|,)", version):
        raise ValueError(f"Wrong Lean version: {version}")
    lock_path = root / "lake-manifest.json"
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    packages = lock["packages"]
    mathlib = next((p for p in packages if p["name"] == "mathlib"), None)
    if mathlib is None or mathlib["rev"] != MATHLIB_REVISION:
        raise ValueError("The Mathlib revision does not match the published pin")
    package_root = (root / lock.get("packagesDir", ".lake/packages")).resolve()
    package_dirs = []
    for package in packages:
        if package["type"] != "git":
            raise ValueError(f"Unpinned dependency type: {package['name']}")
        path = (package_root / package["name"]).resolve()
        if not path.is_relative_to(package_root) or not path.is_dir():
            raise ValueError(f"Missing dependency: {package['name']}; run lake exe cache get")
        actual = command(["git", "rev-parse", "HEAD"], path)
        if actual != package["rev"]:
            raise ValueError(f"Dependency revision mismatch: {package['name']}")
        changed = command(["git", "status", "--porcelain", "--untracked-files=no"], path)
        if changed:
            raise ValueError(f"Tracked dependency files were modified: {package['name']}")
        package_dirs.append(path)
    prefix = Path(command([lean, "--print-prefix"], root)).resolve()
    compiler = (prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")).resolve()
    if not compiler.is_file() or command([str(compiler), "--version"], root) != version:
        raise ValueError("Cannot resolve the checked Lean compiler to an absolute executable")
    stdlib = (prefix / "lib" / "lean").resolve()
    lake_path = command(["lake", "env", "printenv", "LEAN_PATH"], root)
    allowed = []
    for item in lake_path.split(os.pathsep):
        if not item:
            continue
        path = (root / item).resolve()
        if path.is_relative_to(stdlib) or any(path.is_relative_to(p) for p in package_dirs):
            allowed.append(str(path))
    if not allowed:
        raise ValueError("Lake did not supply any pinned dependency search path")
    # Ambient project cache paths are deliberately excluded.
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys(allowed))
    env["LEAN_NUM_THREADS"] = "1"
    fingerprint = hashlib.sha256(json.dumps({
        "lean": version, "lock_sha256": sha256(lock_path), "flags": FLAGS,
    }, sort_keys=True).encode()).hexdigest()
    return env, version, fingerprint, str(compiler)


def check_log(text: str) -> None:
    if "sorryAx" in text or "declaration uses 'sorry'" in text:
        raise ValueError("Lean output reports an admitted proof")
    for match in re.finditer(r"depends on axioms:\s*\[([^]]*)\]", text):
        axioms = {s.strip() for s in match.group(1).split(",") if s.strip()}
        if axioms - STANDARD_AXIOMS:
            raise ValueError("Nonstandard axioms reported: " + ", ".join(sorted(axioms - STANDARD_AXIOMS)))


def write_json(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)


def compile_graph(nodes: dict, targets: list[str], source_root: Path, project_root: Path,
                  out: Path, lean: str, workers: int, resume: bool, axioms: list[str]) -> None:
    if out.exists() and any(out.iterdir()) and not resume:
        raise ValueError(f"Output directory is not empty: {out}; choose a new directory or use --resume")
    env, version, environment_key, lean = dependency_environment(project_root, lean)
    lib, logs = out / "lib", out / "logs"
    lib.mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = str(lib) + os.pathsep + env["LEAN_PATH"]
    reverse = {name: [] for name in nodes}
    degree = {name: len(node["imports"]) for name, node in nodes.items()}
    for name, node in nodes.items():
        for child in node["imports"]:
            reverse[child].append(name)
    ready = [name for name in nodes if degree[name] == 0]
    heapq.heapify(ready)
    completed: dict[str, str] = {}
    failed: list[str] = []
    active = {}
    reused = 0
    started = time.monotonic()
    write_json(out / "result.json", {"status": "in_progress", "targets": targets})

    def run(name: str) -> tuple[str, str, bool, float, str]:
        node = nodes[name]
        if sha256(node["path"]) != node["sha256"]:
            raise ValueError(f"Source changed after manifest verification: {name}")
        key = hashlib.sha256(json.dumps({
            "environment": environment_key, "source": node["sha256"],
            "imports": [(c, completed[c]) for c in node["imports"]],
        }, sort_keys=True).encode()).hexdigest()
        relative = module_path(name)
        obj = (lib / relative).with_suffix(".olean")
        log = (logs / relative).with_suffix(".log")
        receipt = (logs / relative).with_suffix(".json")
        obj.parent.mkdir(parents=True, exist_ok=True)
        log.parent.mkdir(parents=True, exist_ok=True)
        if resume and receipt.exists() and obj.exists():
            recorded = json.loads(receipt.read_text(encoding="utf-8"))
            if recorded.get("build_key") == key and recorded.get("object_sha256") == sha256(obj):
                if sha256(node["path"]) != node["sha256"]:
                    raise ValueError(f"Source changed while checking cached object: {name}")
                return name, key, True, 0.0, "reused_verified_receipt"
        temporary = obj.with_suffix(".partial")
        temporary.unlink(missing_ok=True)
        begin = time.monotonic()
        argv = [lean, *FLAGS, "--root", str(source_root), "-o", str(temporary), str(node["path"])]
        with log.open("w", encoding="utf-8") as stream:
            process = subprocess.run(argv, cwd=source_root, env=env, stdout=stream, stderr=subprocess.STDOUT)
        elapsed = round(time.monotonic() - begin, 2)
        error = "" if process.returncode == 0 else f"Lean exited with {process.returncode}"
        if sha256(node["path"]) != node["sha256"]:
            error = f"Source changed during compilation: {name}"
        if not error:
            try:
                check_log(log.read_text(encoding="utf-8", errors="replace"))
                if not temporary.is_file():
                    raise ValueError("Lean did not produce an object")
            except ValueError as exc:
                error = str(exc)
        if error:
            temporary.unlink(missing_ok=True)
            return name, key, False, elapsed, error
        temporary.replace(obj)
        write_json(receipt, {"module": name, "build_key": key, "source_sha256": node["sha256"],
                             "object_sha256": sha256(obj), "seconds": elapsed, "command": argv})
        return name, key, True, elapsed, "compiled_from_source"

    with ThreadPoolExecutor(max_workers=workers) as pool, (out / "events.jsonl").open("a", encoding="utf-8") as events:
        while ready or active:
            while ready and len(active) < workers and not failed:
                name = heapq.heappop(ready)
                active[pool.submit(run, name)] = name
            if not active:
                break
            done, _ = wait(active, timeout=15, return_when=FIRST_COMPLETED)
            for future in done:
                name = active.pop(future)
                try:
                    name, key, ok, elapsed, status = future.result()
                except (OSError, ValueError, subprocess.CalledProcessError) as exc:
                    key, ok, elapsed, status = "", False, 0.0, str(exc)
                event = {"module": name, "ok": ok, "seconds": elapsed, "status": status}
                events.write(json.dumps(event) + "\n")
                events.flush()
                if not ok:
                    failed.append(name)
                    print(f"FAILED {name}: {status}; see {logs / module_path(name).with_suffix('.log')}", flush=True)
                    continue
                completed[name] = key
                reused += int(status == "reused_verified_receipt")
                if len(completed) % 50 == 0 or elapsed > 60 or len(nodes) - len(completed) < 6:
                    print(f"{len(completed)}/{len(nodes)} {name}: {status} ({elapsed}s)", flush=True)
                for parent in reverse[name]:
                    degree[parent] -= 1
                    if degree[parent] == 0:
                        heapq.heappush(ready, parent)
            write_json(out / "status.json", {"completed": len(completed), "total": len(nodes),
                                             "active": list(active.values()), "failed": failed})
    result = {"status": "failed" if failed else "compiled", "lean": version, "targets": targets,
              "completed_modules": len(completed), "total_modules": len(nodes), "failed": failed,
              "compiled_this_run": len(completed) - reused, "reused_verified_receipts": reused,
              "seconds": round(time.monotonic() - started, 2),
              "completed_at": datetime.now(timezone.utc).isoformat(),
              "axiom_audit": {"status": "not_requested"}}
    if failed or len(completed) != len(nodes):
        result["status"] = "failed"
        write_json(out / "result.json", result)
        raise ValueError("Source compilation did not complete")
    if axioms:
        for name in axioms:
            if not MODULE.fullmatch(name):
                raise ValueError(f"Unsupported declaration name for axiom audit: {name}")
        audit_source = out / "ReleaseAxiomAudit.lean"
        audit_source.write_text("\n".join([*("import " + t for t in targets),
                                            *("#print axioms " + d for d in axioms)]) + "\n", encoding="utf-8")
        audit_log = out / "axioms.log"
        with audit_log.open("w", encoding="utf-8") as stream:
            process = subprocess.run([lean, *FLAGS, "--root", str(out), str(audit_source)],
                                     cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
        try:
            if process.returncode:
                raise ValueError(f"Axiom audit exited with {process.returncode}")
            text = audit_log.read_text(encoding="utf-8", errors="replace")
            check_log(text)
            for name in axioms:
                if not re.search(r"'" + re.escape(name) + r"' (?:depends on axioms:|does not depend on any axioms)", text):
                    raise ValueError(f"No axiom report for {name}")
            result["axiom_audit"] = {"status": "passed", "declarations": axioms, "allowed_axioms": sorted(STANDARD_AXIOMS)}
        except ValueError as exc:
            result["axiom_audit"] = {"status": "failed", "error": str(exc)}
            result["status"] = "failed"
            write_json(out / "result.json", result)
            raise
    result["completed_at"] = datetime.now(timezone.utc).isoformat()
    result["seconds"] = round(time.monotonic() - started, 2)
    write_json(out / "result.json", result)
    print(f"Verified the build closure of {len(nodes)} project modules "
          f"({len(completed) - reused} compiled now; {reused} reused with checked receipts). "
          f"Axiom audit: {result['axiom_audit']['status']}.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--manifest", type=Path, default=Path("source-manifest.json"))
    parser.add_argument("--target", action="append", help="Entry module; repeat or separate names with commas")
    parser.add_argument("--out", type=Path, default=Path(".replay"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--resume", action="store_true", help="Reuse only objects whose receipts and hashes match")
    parser.add_argument("--check-sources", action="store_true", help="Check all distributed source hashes/imports without running Lean")
    parser.add_argument("--dry-run", action="store_true", help="Write the selected source compilation plan without running Lean")
    parser.add_argument("--axiom", action="append", default=[], help="Fully qualified declaration for a post-build #print axioms check")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    root = args.root.resolve()
    manifest, source_root = read_manifest(root, root / args.manifest)
    targets = [s for group in args.target for s in group.split(",")] if args.target else manifest["targets"]
    targets = list(dict.fromkeys(targets))
    if not targets:
        raise ValueError("No entry targets")
    hashes = manifest["source_sha256"]
    selected = list(hashes) if args.check_sources else targets
    nodes, order, external = graph(source_root, hashes, selected)
    print(f"Verified {len(nodes)} source hashes; local import closure is complete.")
    if args.check_sources or args.dry_run:
        if args.dry_run:
            out = (root / args.out).resolve()
            write_json(out / "plan.json", {"status": "source_check_only", "targets": targets,
                                           "modules": order, "external_imports": sorted(external)})
        print("No Lean code was compiled. This is a source-integrity and dependency check only.")
        return
    out = (root / args.out).resolve()
    compile_graph(nodes, targets, source_root, root, out, args.lean, args.workers,
                  args.resume, args.axiom or manifest.get("axiom_targets", []))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError, KeyError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        sys.exit(1)
