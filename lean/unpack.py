#!/usr/bin/env python3
"""Unpack the published generated Lean sources after checking their hashes.

Only regular .lean files named in source-manifest.json are accepted. Existing
files must already have the expected content. This checks source integrity;
it neither invokes Lean nor proves that the sources compile.
"""

from __future__ import annotations

import argparse
import bisect
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile

from build import module_path, read_manifest, safe_path, sha256, unique_json, validate_file_record


class PartStream(io.RawIOBase):
    """Read consecutive files as one seekable byte stream, without joining them."""

    def __init__(self, paths: list[Path]):
        super().__init__()
        if not paths:
            raise ValueError("A multipart stream needs at least one part")
        self.paths = paths
        self.starts = [0]
        for path in paths:
            if not path.is_file():
                raise ValueError(f"Archive part is not a regular file: {path.name}")
            size = path.stat().st_size
            if size <= 0:
                raise ValueError(f"Empty archive part: {path.name}")
            self.starts.append(self.starts[-1] + size)
        self.position = 0
        self.handle = None
        self.part_index = None

    def readable(self) -> bool:
        return True

    def seekable(self) -> bool:
        return True

    def tell(self) -> int:
        return self.position

    def seek(self, offset: int, whence: int = io.SEEK_SET) -> int:
        if self.closed:
            raise ValueError("I/O on a closed multipart stream")
        if whence == io.SEEK_CUR:
            offset += self.position
        elif whence == io.SEEK_END:
            offset += self.starts[-1]
        elif whence != io.SEEK_SET:
            raise ValueError("Invalid seek mode")
        if offset < 0:
            raise ValueError("Negative seek offset")
        self.position = offset
        return offset

    def read(self, size: int = -1) -> bytes:
        if self.closed:
            raise ValueError("I/O on a closed multipart stream")
        if self.position >= self.starts[-1] or size == 0:
            return b""
        remaining = self.starts[-1] - self.position
        size = remaining if size < 0 else min(size, remaining)
        result = bytearray()
        while size:
            index = bisect.bisect_right(self.starts, self.position) - 1
            if self.part_index != index:
                if self.handle is not None:
                    self.handle.close()
                self.handle = self.paths[index].open("rb")
                self.part_index = index
            self.handle.seek(self.position - self.starts[index])
            take = min(size, self.starts[index + 1] - self.position)
            block = self.handle.read(take)
            if len(block) != take:
                raise OSError(f"Short read in archive part: {self.paths[index].name}")
            result.extend(block)
            self.position += take
            size -= take
        return bytes(result)

    def readinto(self, buffer) -> int:
        data = self.read(len(buffer))
        buffer[:len(data)] = data
        return len(data)

    def close(self) -> None:
        if getattr(self, "handle", None) is not None:
            self.handle.close()
        super().close()


def archive_parts(root: Path, entry: dict, used_parts: set[Path],
                  logical_paths: set[Path]) -> list[Path]:
    """Verify each physical file and the complete logical archive before reading."""
    validate_file_record(entry)
    if entry["format"] != "tar.xz":
        raise ValueError(f"Unsupported archive format: {entry['format']}")
    safe_path(root, entry["path"])
    multipart = "parts" in entry
    records = entry["parts"] if multipart else [entry]
    if not isinstance(records, list) or not records:
        raise ValueError(f"Archive parts must be a nonempty list: {entry['path']}")
    paths = []
    total = 0
    combined = hashlib.sha256()
    for record in records:
        validate_file_record(record)
        path = safe_path(root, record["path"])
        if multipart and path in logical_paths:
            raise ValueError(f"Part path collides with a logical archive path: {record['path']}")
        if path in used_parts:
            raise ValueError(f"Repeated archive file or part: {record['path']}")
        used_parts.add(path)
        if record["size"] == 0:
            raise ValueError(f"Empty archive part: {record['path']}")
        if not path.is_file():
            raise ValueError(f"Archive file or part is not a regular file: {record['path']}")
        if path.stat().st_size != record["size"]:
            label = "Archive part" if multipart else "Archive"
            raise ValueError(f"{label} size/hash mismatch: {record['path']}")
        actual_size = 0
        part_hash = hashlib.sha256()
        with path.open("rb") as stream:
            while data := stream.read(min(1024 * 1024, record["size"] - actual_size + 1)):
                actual_size += len(data)
                if actual_size > record["size"]:
                    raise ValueError(f"Archive file grew while checking: {record['path']}")
                part_hash.update(data)
                combined.update(data)
        if actual_size != record["size"] or part_hash.hexdigest() != record["sha256"]:
            label = "Archive part" if multipart else "Archive"
            raise ValueError(f"{label} size/hash mismatch: {record['path']}")
        total += actual_size
        paths.append(path)
    if total != entry["size"] or combined.hexdigest() != entry["sha256"]:
        raise ValueError(f"Combined archive size/hash mismatch: {entry['path']}")
    return paths


def unpack(root: Path, archive_manifest: Path, source_manifest: Path, verify_only: bool) -> dict:
    manifest, source_root = read_manifest(root, source_manifest)
    expected = {module_path(name).as_posix(): value for name, value in manifest["source_sha256"].items()}
    archive_data = unique_json(archive_manifest.read_text(encoding="utf-8"))
    if not isinstance(archive_data, dict):
        raise ValueError("The archive manifest must be a JSON object")
    entries = archive_data["archives"]
    if not isinstance(entries, list):
        raise ValueError("archives must be a list")
    if not entries:
        return {"archives": 0, "source_files": 0, "written_files": 0}
    archives = []
    paths = set()
    used_parts = set()
    for entry in entries:
        validate_file_record(entry)
        path = safe_path(root, entry["path"])
        if str(path) in paths:
            raise ValueError(f"Repeated archive: {entry['path']}")
        paths.add(str(path))
    logical_paths = {Path(path) for path in paths}
    for entry in entries:
        archives.append((entry, archive_parts(root, entry, used_parts, logical_paths)))
    seen = set()
    written = 0
    for entry, parts in archives:
        count = 0
        source_bytes = 0
        with PartStream(parts) as compressed, tarfile.open(fileobj=compressed, mode="r|xz") as archive:
            for member in archive:
                if not member.isfile() or member.name not in expected or member.name in seen:
                    raise ValueError(f"Unexpected, repeated or nonregular archive member: {member.name}")
                seen.add(member.name)
                destination = safe_path(source_root, member.name)
                stream = archive.extractfile(member)
                if stream is None:
                    raise ValueError(f"Unreadable archive member: {member.name}")
                digest = hashlib.sha256()
                size = 0
                temporary = None
                existing = destination.exists()
                if existing and (not destination.is_file() or sha256(destination) != expected[member.name]):
                    raise ValueError(f"Existing source has different content: {member.name}")
                try:
                    if not verify_only and not existing:
                        destination.parent.mkdir(parents=True, exist_ok=True)
                        handle = tempfile.NamedTemporaryFile(prefix=".unpack-", dir=destination.parent, delete=False)
                        temporary = Path(handle.name)
                    else:
                        handle = None
                    try:
                        while data := stream.read(1024 * 1024):
                            size += len(data)
                            digest.update(data)
                            if handle is not None:
                                handle.write(data)
                    finally:
                        stream.close()
                        if handle is not None:
                            handle.close()
                    if size != member.size or digest.hexdigest() != expected[member.name]:
                        raise ValueError(f"Source hash mismatch in archive: {member.name}")
                    if temporary is not None:
                        temporary.chmod(0o644)
                        temporary.replace(destination)
                        temporary = None
                        written += 1
                finally:
                    if temporary is not None:
                        temporary.unlink(missing_ok=True)
                count += 1
                source_bytes += member.size
        if "modules" in entry and entry["modules"] != count:
            raise ValueError(f"Archive module count mismatch: {entry['path']}")
        if "source_bytes" in entry and entry["source_bytes"] != source_bytes:
            raise ValueError(f"Archive source byte count mismatch: {entry['path']}")
        print(f"Verified {Path(entry['path']).name}: {count} generated source files", flush=True)
    if not verify_only:
        missing = [name for name in expected if not (source_root / name).is_file()]
        if missing:
            raise ValueError("Incomplete source distribution; missing: " + ", ".join(missing[:10]))
    return {"archives": len(archives), "source_files": len(seen), "written_files": written}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--archives", type=Path, default=Path("archives.json"))
    parser.add_argument("--manifest", type=Path, default=Path("source-manifest.json"))
    parser.add_argument("--verify-only", action="store_true", help="Check archive and embedded source hashes without extracting")
    args = parser.parse_args()
    root = args.root.resolve()
    result = unpack(root, root / args.archives, root / args.manifest, args.verify_only)
    print(json.dumps({"status": "verified", **result}, sort_keys=True))
    print("No Lean code was compiled. Run build.py to compile the chosen source closure.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, tarfile.TarError) as error:
        print(f"ERROR: {error}", file=sys.stderr)
        sys.exit(1)
