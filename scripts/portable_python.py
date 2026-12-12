"""Prepare a standalone Windows x64 Python with Tcl/Tk for the offline app."""

from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "runtime/python"
CACHE = ROOT / ".tmp/pyportable"
NAME = "cpython-3.12.16+20261211-x86_64-pc-windows-msvc-install_only_stripped.tar.gz"
RELEASE = "https://github.com/astral-sh/python-build-standalone/releases/download/20261211/"
SHA256 = "7e10570ab4d0c7b21560f86ddf8b2214f4192a9ec4428c57b8250adab68755cd"
LIBS = {
    "_bz2.pyd",
    "_ctypes.pyd",
    "_decimal.pyd",
    "_lzma.pyd",
    "_queue.pyd",
    "_tkinter.pyd",
    "libffi-8.dll",
    "select.pyd",
    "tcl86t.dll",
    "tk86t.dll",
    "unicodedata.pyd",
    "zlib1.dll",
}
BIN = {
    "python.exe",
    "pythonw.exe",
    "python3.dll",
    "python312.dll",
    "vcruntime140.dll",
    "vcruntime140_1.dll",
    "LICENSE.txt",
}
SKIP = {
    "site-packages",
    "ensurepip",
    "venv",
    "idlelib",
    "lib2to3",
    "turtledemo",
    "sqlite3",
    "asyncio",
    "multiprocessing",
    "http",
    "ftplib.py",
    "imaplib.py",
    "poplib.py",
    "smtplib.py",
    "socket.py",
    "socketserver.py",
    "ssl.py",
    "telnetlib.py",
    "xmlrpc",
    "wsgiref",
    "unittest",
}
# No site initialization. Resolve the application root relative to python312.dll.
PTH = b"DLLs\r\nLib\r\n..\\..\r\n"


def local(path: Path) -> Path:
    if not path.resolve().is_relative_to(ROOT):
        raise ValueError(f"Destination must remain inside project: {path.name}")
    return path


def archive(download: bool) -> Path:
    path = local(CACHE / NAME)
    if not path.exists() and download:
        import urllib.request

        with urllib.request.urlopen(RELEASE + NAME.replace("+", "%2B"), timeout=90) as response:
            data = response.read(32 * 1024 * 1024)
        if sha256(data).hexdigest() != SHA256:
            raise ValueError("Downloaded Python archive SHA-256 mismatch")
        path.write_bytes(data)
    if not path.exists():
        raise FileNotFoundError(
            "Missing Python archive. Run scripts/portable_python.py --download once."
        )
    if sha256(path.read_bytes()).hexdigest() != SHA256:
        raise ValueError("Cached Python archive SHA-256 mismatch")
    return path


def keep(p: PurePosixPath) -> bool:
    if p.name in BIN and len(p.parts) == 1:
        return True
    if p.parts[0] == "DLLs":
        return len(p.parts) == 2 and p.name in LIBS
    if p.parts[0] == "Lib":
        return p.parts[1] not in SKIP and "__pycache__" not in p.parts and p.suffix == ".py"
    if p.parts[0] == "tcl":
        return p.parts[1] in ("tcl8.6", "tk8.6")
    return False


def materialize(source: Path, check: bool) -> None:
    expected = set()

    def install(name: str, data: bytes):
        p = local(DEST / name)
        expected.add(p)
        if not p.exists() or p.read_bytes() != data:
            if check:
                raise ValueError(f"Unexpected contents or missing file: {name}")
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)

    with tarfile.open(source, "r:gz") as tar:
        for item in tar:
            if not item.isfile():
                continue
            name = PurePosixPath(item.name).relative_to("python")
            if ".." in name.parts or "\\" in item.name or ":" in item.name:
                raise ValueError(f"Unsafe path in archive: {item.name}")
            if keep(name):
                install(name.as_posix(), tar.extractfile(item).read())
    install("python312._pth", PTH)
    unexpected = [p for p in DEST.rglob("*") if p.is_file() and p not in expected]
    if unexpected:
        raise ValueError(f"Unexpected file in runtime, refusing to package: {unexpected[0].name}")
    print(
        f"Python runtime verified: {len(expected)} files, {sum(p.stat().st_size for p in expected):,} B"
    )


def smoke_test():
    # No user environment, no system Python on PATH, no interactive windows.
    env = {
        "SystemRoot": os.environ["SystemRoot"],
        "PATH": str(Path(os.environ["SystemRoot"]) / "System32"),
        "TEMP": str(CACHE),
        "TMP": str(CACHE),
        "TMPDIR": str(CACHE),
    }
    probe = """
import bz2, ctypes, hashlib, importlib.util, lzma, pathlib, sys, tkinter, zipfile, zlib
import gui, nano
from src.engine import Prover
root = pathlib.Path(sys.executable).resolve().parents[2]
assert sys.flags.isolated and sys.flags.no_site
assert all(pathlib.Path(s).resolve().is_relative_to(root) for s in sys.path)
assert all(importlib.util.find_spec(name) is None for name in ('pip', 'ensurepip', '_socket', '_ssl'))
tcl = tkinter.Tcl()
assert pathlib.Path(tcl.eval('info library')).resolve().is_relative_to(root)
assert tcl.eval('expr {40 + 2}') == '42'
assert Prover().policy.rank('theorem ready : 1 = 1')
print(sys.version.split()[0], 'Tcl', tcl.eval('info patchlevel'), 'Tk', tkinter.TkVersion)
"""
    subprocess.run(
        [DEST / "python.exe", "-B", "-X", "utf8", "-c", probe],
        env=env,
        cwd=CACHE,
        check=True,
        timeout=45,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--download", action="store_true", help="Fetch the pinned public archive if missing"
    )
    parser.add_argument(
        "--check", action="store_true", help="Verify against archive without writing runtime"
    )
    args = parser.parse_args()
    if sys.platform != "win32":
        parser.error("This runtime targets Windows x64")
    local(CACHE).mkdir(parents=True, exist_ok=True)
    materialize(archive(args.download), args.check)
    smoke_test()


if __name__ == "__main__":
    main()
