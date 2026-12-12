"""Restore a pinned Mathlib v4.36.0 subset. Only --download enables network I/O."""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import http.client
import os
from pathlib import Path
import re
import subprocess
import threading
import time


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "vendor" / "mathlib"
CACHE = ROOT / ".tmp" / "mathlib-artifacts"
MANIFEST_HASH = "90b59d3882c093e0865a6ed7567840bc4d91c6cd504d79f73e4e868335a19ab4"
HOST = "cache.mathlib.org"
WORKER = threading.local()


def artifacts() -> list[tuple[str, str]]:
    text = (OUT / "artifacts.sha256").read_text(encoding="utf-8")
    if hashlib.sha256(text.encode()).hexdigest() != MANIFEST_HASH:
        raise ValueError("The pinned Mathlib manifest has changed")
    result = []
    for line in text.splitlines():
        digest, name, _module = line.split()
        if not re.fullmatch(r"[0-9a-f]{16}\.ltar", name):
            raise ValueError(f"Invalid artifact name {name}")
        result.append((name, digest))
    return result


def ensure_archive(item: tuple[str, str], download: bool) -> Path:
    name, digest = item
    path = CACHE / name
    if path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == digest:
        return path
    if not download:
        raise ValueError(f"Missing or invalid {name}. To download public artifacts, specify --download.")
    if not hasattr(WORKER, "conn"):
        WORKER.conn = http.client.HTTPSConnection(HOST, timeout=25)
    for attempt in range(3):
        try:
            WORKER.conn.request("GET", "/mathlib4-master/f/" + name,
                                headers={"User-Agent": "mathlib4-cache/4.36.0"})
            response = WORKER.conn.getresponse()
            data = response.read()
            if response.status != 200:
                raise OSError(f"HTTP {response.status} for {name}")
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"SHA-256 mismatch for {name}")
            path.write_bytes(data)
            return path
        except (OSError, http.client.HTTPException):
            WORKER.conn.close()
            if attempt == 2:
                raise
            time.sleep(attempt + 1)
    raise RuntimeError(name)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--download", action="store_true", help="GET missing files from the official cache")
    parser.add_argument("--check", action="store_true", help="Verify .ltar files without unpacking")
    parser.add_argument("--lean", type=Path, help="Path to the Lean 4.36.0 toolchain binary, not an elan proxy")
    args = parser.parse_args()
    CACHE.mkdir(parents=True, exist_ok=True)
    suffix = ".exe" if os.name == "nt" else ""
    home = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0"
    lean = args.lean or home / "bin" / ("lean" + suffix)
    tar = lean.with_name("leantar" + suffix)
    env = {**os.environ, "TEMP": str(CACHE), "TMP": str(CACHE), "TMPDIR": str(CACHE)}
    if not args.check:
        if not lean.is_file() or not tar.is_file():
            parser.error("Pass --lean pointing to Lean 4.36.0 with leantar in the same folder")
        version = subprocess.check_output([str(lean.resolve()), "--version"], env=env, timeout=20)
        if b"version 4.36.0," not in version:
            parser.error("Expected Lean 4.36.0")
    with concurrent.futures.ThreadPoolExecutor(12) as pool:
        paths = list(pool.map(lambda item: ensure_archive(item, args.download), artifacts()))
    print(f"Verified SHA-256 for {len(paths)} Mathlib cache files")
    if args.check:
        return
    subprocess.run([str(tar.resolve()), "-x", "-"], check=True, cwd=OUT, env=env,
                   input="\n".join(str(path) for path in paths).encode(), timeout=600)
    print("Installed Mathlib subset using vendor/mathlib.json")


if __name__ == "__main__":
    main()
