"""Offline packaging/orchestration tests; these do not execute a Lean prover."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import build
import unpack


def digest(value):
    return hashlib.sha256(value).hexdigest()


class ReleaseScriptTests(unittest.TestCase):
    def test_header_nested_comments_and_multiple_imports(self):
        text = "\ufeff/- outer /- import Bad -/ comment -/\nprelude\nimport Init\nimport A.B C.D\nimport\nE.F\n-- import Bad\nnoncomputable section\n"
        self.assertEqual(build.imports(text), ["Init", "A.B", "C.D", "E.F"])
        self.assertEqual(build.imports('import A\n#eval "import Bad"'), ["A"])
        with self.assertRaises(ValueError):
            build.imports("/- unterminated")
        with self.assertRaises(ValueError):
            build.imports("import")

    def test_graph_rejects_missing_hashes_and_cycles(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            a = b"import B Mathlib.Data.Real.Basic\ndef a := 1\n"
            b = b"def b := 2\n"
            (root / "A.lean").write_bytes(a)
            (root / "B.lean").write_bytes(b)
            hashes = {"A": digest(a), "B": digest(b)}
            nodes, order, external = build.graph(root, hashes, ["A"])
            self.assertEqual(order, ["B", "A"])
            self.assertEqual(external, {"Mathlib.Data.Real.Basic"})
            with self.assertRaisesRegex(ValueError, "Unresolved local import"):
                build.graph(root, {"A": digest(a)}, ["A"])
            (root / "B.lean").write_text("import A\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Source hash mismatch"):
                build.graph(root, hashes, ["A"])
            hashes["B"] = digest(b"import A\n")
            with self.assertRaisesRegex(ValueError, "Cycle"):
                build.graph(root, hashes, ["A"])

    def make_distribution(self, root, name="Generated/Proof.lean", content=b"theorem checked : True := True.intro\n"):
        archive = root / "sources.tar.xz"
        with tarfile.open(archive, "w:xz") as stream:
            info = tarfile.TarInfo(name)
            info.size = len(content)
            stream.addfile(info, io.BytesIO(content))
        (root / "source-manifest.json").write_text(json.dumps({
            "source_sha256": {"Generated.Proof": digest(content)}, "targets": ["Generated.Proof"],
        }), encoding="utf-8")
        (root / "archives.json").write_text(json.dumps({"archives": [{
            "path": "sources.tar.xz", "format": "tar.xz", "size": archive.stat().st_size,
            "sha256": build.sha256(archive),
        }]}), encoding="utf-8")

    def split_distribution(self, root):
        archive = root / "sources.tar.xz"
        data = archive.read_bytes()
        chunks = [data[:1], data[1:7], data[7:43], data[43:]]
        records = []
        for index, contents in enumerate(chunks):
            path = f"parts/source.part{index:03}"
            file = root / path
            file.parent.mkdir(exist_ok=True)
            file.write_bytes(contents)
            records.append({"path": path, "size": len(contents), "sha256": digest(contents)})
        metadata = json.loads((root / "archives.json").read_text())
        metadata["archives"][0]["parts"] = records
        (root / "archives.json").write_text(json.dumps(metadata))
        return metadata

    def write_hash_shards(self, root, contents):
        records = []
        for index, content in enumerate(contents):
            data = json.dumps(content).encode() if isinstance(content, dict) else content
            path = f"source-hashes/part-{index:03}.json"
            file = root / path
            file.parent.mkdir(exist_ok=True)
            file.write_bytes(data)
            records.append({"path": path, "size": len(data), "sha256": digest(data)})
        metadata = {"hash_files": records, "targets": ["A"]}
        (root / "source-manifest.json").write_text(json.dumps(metadata))
        return metadata

    def test_part_stream_read_and_seek_across_boundaries(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            data = bytes(range(251)) * 3
            cuts = [0, 1, 3, 17, 128, len(data)]
            paths = []
            for index, (left, right) in enumerate(zip(cuts, cuts[1:])):
                path = root / f"part-{index}"
                path.write_bytes(data[left:right])
                paths.append(path)
            expected = io.BytesIO(data)
            with unpack.PartStream(paths) as actual:
                for length in [0, 1, 2, 13, 111, 3, 256, 1024]:
                    self.assertEqual(actual.read(length), expected.read(length))
                    self.assertEqual(actual.tell(), expected.tell())
                for offset, mode in [(2, io.SEEK_SET), (-2, io.SEEK_END), (10, io.SEEK_CUR), (0, io.SEEK_SET)]:
                    self.assertEqual(actual.seek(offset, mode), expected.seek(offset, mode))
                    self.assertEqual(actual.read(20), expected.read(20))
                actual.seek(0)
                buffer = bytearray(19)
                self.assertEqual(actual.readinto(buffer), 19)
                self.assertEqual(buffer, data[:19])
                with self.assertRaises(ValueError):
                    actual.seek(-1)
            with self.assertRaises(ValueError):
                actual.read(1)

    def test_multipart_prefers_parts_and_does_not_join(self):
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            self.make_distribution(root)
            self.split_distribution(root)
            whole = root / "sources.tar.xz"
            whole.write_bytes(b"deliberately invalid whole archive")
            args = (root, root / "archives.json", root / "source-manifest.json")
            self.assertEqual(unpack.unpack(*args, True)["source_files"], 1)
            self.assertEqual(whole.read_bytes(), b"deliberately invalid whole archive")
            whole.unlink()
            self.assertEqual(unpack.unpack(*args, False)["written_files"], 1)
            self.assertFalse(whole.exists())
            self.assertEqual((root / "Generated/Proof.lean").read_bytes(), b"theorem checked : True := True.intro\n")

    def test_multipart_rejects_tampering_order_missing_and_duplicate_parts(self):
        cases = ["corrupt-final", "reverse", "missing", "duplicate", "unsafe", "bool-size", "logical-collision"]
        for case in cases:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                self.make_distribution(root)
                metadata = self.split_distribution(root)
                parts = metadata["archives"][0]["parts"]
                if case == "corrupt-final":
                    path = root / parts[-1]["path"]
                    data = path.read_bytes()
                    path.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
                elif case == "reverse":
                    parts.reverse()
                elif case == "missing":
                    (root / parts[-1]["path"]).unlink()
                elif case == "duplicate":
                    parts.append(dict(parts[0]))
                elif case == "unsafe":
                    parts[0]["path"] = "../outside"
                elif case == "bool-size":
                    parts[0]["size"] = True
                else:
                    entry = metadata["archives"][0]
                    entry["parts"] = [{key: entry[key] for key in ("path", "size", "sha256")}]
                (root / "archives.json").write_text(json.dumps(metadata))
                with self.assertRaises(ValueError):
                    unpack.unpack(root, root / "archives.json", root / "source-manifest.json", True)

    def test_multipart_still_checks_embedded_source_hashes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_distribution(root)
            self.split_distribution(root)
            manifest = json.loads((root / "source-manifest.json").read_text())
            manifest["source_sha256"]["Generated.Proof"] = "0" * 64
            (root / "source-manifest.json").write_text(json.dumps(manifest))
            with self.assertRaisesRegex(ValueError, "Source hash mismatch in archive"):
                unpack.unpack(root, root / "archives.json", root / "source-manifest.json", False)
            self.assertFalse((root / "Generated/Proof.lean").exists())

    def test_sharded_manifest_loads_and_checks_source_graph(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {"A": b"import B\ndef a := 1\n", "B": b"def b := 2\n"}
            hashes = {name: digest(data) for name, data in sources.items()}
            for name, data in sources.items():
                (root / f"{name}.lean").write_bytes(data)
            metadata = self.write_hash_shards(root, [{"A": hashes["A"]}, {"B": hashes["B"]}])
            metadata["module_count"] = 2
            (root / "source-manifest.json").write_text(json.dumps(metadata))
            manifest, source_root = build.read_manifest(root, root / "source-manifest.json")
            self.assertEqual(manifest["source_sha256"], hashes)
            self.assertEqual(build.graph(source_root, hashes, ["A"])[1], ["B", "A"])

    def test_sharded_manifest_rejects_tampering_and_duplicates(self):
        cases = ["tamper", "duplicate-file", "duplicate-module", "duplicate-key", "unsafe", "inline-too", "count", "negative-size"]
        for case in cases:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                data = {"A": digest(b"source")}
                if case == "duplicate-key":
                    contents = ('{"A":"' + data["A"] + '","A":"' + data["A"] + '"}').encode()
                    metadata = self.write_hash_shards(root, [contents])
                elif case == "duplicate-module":
                    metadata = self.write_hash_shards(root, [data, data])
                else:
                    metadata = self.write_hash_shards(root, [data])
                record = metadata["hash_files"][0]
                if case == "tamper":
                    path = root / record["path"]
                    original = path.read_bytes()
                    path.write_bytes(b"[" + original[1:])
                elif case == "duplicate-file":
                    metadata["hash_files"].append(dict(record))
                elif case == "unsafe":
                    record["path"] = "../outside.json"
                elif case == "inline-too":
                    metadata["source_sha256"] = data
                elif case == "count":
                    metadata["module_count"] = 2
                elif case == "negative-size":
                    record["size"] = -1
                (root / "source-manifest.json").write_text(json.dumps(metadata))
                with self.assertRaises(ValueError):
                    build.read_manifest(root, root / "source-manifest.json")

    def test_distribution_files_must_be_regular_and_not_symlinks(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            data = {"A": digest(b"source")}
            metadata = self.write_hash_shards(root, [data])
            record = metadata["hash_files"][0]
            path = root / record["path"]
            original = path.read_bytes()
            path.unlink()
            path.mkdir()
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                build.read_manifest(root, root / "source-manifest.json")
            path.rmdir()
            target = root / "real.json"
            target.write_bytes(original)
            path.symlink_to(target)
            with self.assertRaisesRegex(ValueError, "Symbolic link"):
                build.read_manifest(root, root / "source-manifest.json")

    def test_unpack_hashes_and_idempotence(self):
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            self.make_distribution(root)
            args = (root, root / "archives.json", root / "source-manifest.json")
            report = unpack.unpack(*args, True)
            self.assertEqual(report["written_files"], 0)
            self.assertFalse((root / "Generated").exists())
            report = unpack.unpack(*args, False)
            self.assertEqual(report["written_files"], 1)
            report = unpack.unpack(*args, False)
            self.assertEqual(report["written_files"], 0)
            (root / "Generated" / "Proof.lean").write_text("changed")
            with self.assertRaisesRegex(ValueError, "Existing source has different"):
                unpack.unpack(*args, False)

    def test_unpack_rejects_corruption_and_escaping_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_distribution(root)
            args = (root, root / "archives.json", root / "source-manifest.json")
            with (root / "sources.tar.xz").open("ab") as stream:
                stream.write(b"corrupt")
            with self.assertRaisesRegex(ValueError, "Archive size/hash mismatch"):
                unpack.unpack(*args, False)
            self.make_distribution(root, name="../escape.lean")
            with self.assertRaisesRegex(ValueError, "Unexpected"):
                unpack.unpack(*args, False)
            for path in ["../escape", "/absolute", "./noncanonical", "a//b"]:
                with self.assertRaises(ValueError):
                    unpack.safe_path(root, path)

    def test_log_rejects_nonstandard_axioms_and_admission(self):
        build.check_log("'T' depends on axioms: [propext, Classical.choice, Quot.sound]")
        for text in ["declaration uses 'sorry'", "'T' depends on axioms: [sorryAx]", "'T' depends on axioms: [CustomAxiom]"]:
            with self.assertRaises(ValueError):
                build.check_log(text)

    def test_dependency_path_and_compiler_are_pinned(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            package = root / ".lake" / "packages" / "mathlib"
            package.mkdir(parents=True)
            prefix = root / "toolchain"
            compiler = prefix / "bin" / "lean"
            compiler.parent.mkdir(parents=True)
            compiler.write_text("fixture only")
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
            (root / "lake-manifest.json").write_text(json.dumps({"packages": [{
                "name": "mathlib", "type": "git", "rev": build.MATHLIB_REVISION,
            }]}))
            version = "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
            dep_path = package / ".lake" / "build" / "lib" / "lean"
            def command(argv, cwd):
                if argv[-1] == "--version":return version
                if argv[-1] == "--print-prefix":return str(prefix)
                if argv[:2] == ["git", "rev-parse"]:return build.MATHLIB_REVISION
                if argv[:2] == ["git", "status"]:return ""
                if argv[:2] == ["lake", "env"]:
                    return os.pathsep.join([str(root / ".lake/build/lib/lean"), str(dep_path), "/untrusted"])
                self.fail(argv)
            with patch.object(build, "command", side_effect=command):
                env, actual, _, resolved = build.dependency_environment(root, "lean")
            self.assertEqual(actual, version)
            self.assertEqual(resolved, str(compiler))
            self.assertEqual(env["LEAN_PATH"], str(dep_path))

    def test_compiler_supervision_and_resume(self):
        # This stub only tests orchestration. Its output is never Lean proof evidence.
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            stub = root / "compiler_stub"
            stub.write_text("#!" + sys.executable + "\nimport sys,pathlib\na=sys.argv[1:]\np=pathlib.Path(a[-1])\nif 'FAIL' in p.read_text():sys.exit(7)\npathlib.Path(a[a.index('-o')+1]).write_bytes(b'fixture object only')\n", encoding="utf-8")
            stub.chmod(0o755)
            data = {"A": b"import B\ndef a := 1\n", "B": b"def b := 2\n"}
            for name, contents in data.items():
                (root / (name + ".lean")).write_bytes(contents)
            hashes = {name: digest(contents) for name, contents in data.items()}
            nodes, _, _ = build.graph(root, hashes, ["A"])
            out = root / "out"
            env = dict(os.environ, LEAN_PATH="")
            with patch.object(build, "dependency_environment", return_value=(env, "fixture", "fixture", str(stub))):
                build.compile_graph(nodes, ["A"], root, root, out, str(stub), 2, False, [])
                self.assertEqual(json.loads((out / "result.json").read_text())["completed_modules"], 2)
                build.compile_graph(nodes, ["A"], root, root, out, str(stub), 2, True, [])
                entries = [json.loads(line) for line in (out / "events.jsonl").read_text().splitlines()]
                self.assertTrue(all(r["status"] == "reused_verified_receipt" for r in entries[-2:]))
                (root / "B.lean").write_text("def b := 2 -- FAIL\n")
                hashes["B"] = build.sha256(root / "B.lean")
                nodes, _, _ = build.graph(root, hashes, ["A"])
                with self.assertRaisesRegex(ValueError, "did not complete"):
                    build.compile_graph(nodes, ["A"], root, root, out, str(stub), 1, True, [])
                self.assertEqual(json.loads((out / "result.json").read_text())["status"], "failed")

    def test_source_edit_during_compilation_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stdout(io.StringIO()):
            root = Path(directory)
            source = root / "A.lean"
            source.write_text("theorem a : True := True.intro\n")
            stub = root / "editing_compiler_stub"
            stub.write_text("#!" + sys.executable + "\nimport sys,pathlib\na=sys.argv[1:]\np=pathlib.Path(a[-1])\np.write_text(p.read_text()+'-- changed during compilation\\n')\npathlib.Path(a[a.index('-o')+1]).write_bytes(b'fixture only')\n")
            stub.chmod(0o755)
            nodes, _, _ = build.graph(root, {"A": build.sha256(source)}, ["A"])
            env = dict(os.environ, LEAN_PATH="")
            out = root / "out"
            with patch.object(build, "dependency_environment", return_value=(env, "fixture", "fixture", str(stub))):
                with self.assertRaisesRegex(ValueError, "did not complete"):
                    build.compile_graph(nodes, ["A"], root, root, out, str(stub), 1, False, [])
            self.assertFalse((out / "lib/A.olean").exists())
            self.assertEqual(json.loads((out / "result.json").read_text())["failed"], ["A"])


if __name__ == "__main__":
    unittest.main()
