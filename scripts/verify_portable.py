"""Extract the actual release into a fresh local path and exercise both user entry points."""

from __future__ import annotations

from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
TMP = ROOT / ".tmp"


def unpack(kind, dest):
    path = DIST / f"NanoLean-{kind.title()}-win64.zip"
    with path.open("rb") as file:
        digest = hashlib.file_digest(file, "sha256").hexdigest()
    if digest != (DIST / (path.name + ".sha256")).read_text("ascii").split()[0]:
        raise ValueError("ZIP hash mismatch")
    if dest.exists() and any(dest.iterdir()):
        raise FileExistsError("Choose a new empty extraction folder.")
    dest.mkdir(exist_ok=True, parents=True)
    print("Extracting", kind, dest, flush=True)
    with zipfile.ZipFile(path) as archive:
        for info in archive.infolist():
            target = Path(info.filename)
            if target.anchor or ".." in target.parts or "\\" in info.filename or ":" in info.filename:
                raise ValueError("Invalid member path")
            if any(part in target.parts for part in ("outputs", ".tmp", ".git", "__pycache__")):
                raise ValueError("Unexpected file in bundle")
        archive.extractall(dest)
    print("Unpacked all files and verified CRC", flush=True)


def verify(dest, kind):
    root = os.environ["SystemRoot"]
    env = {
        "SystemRoot": root,
        "WINDIR": root,
        "PATH": str(Path(root) / "System32"),
        "COMSPEC": os.environ["COMSPEC"],
        "USERPROFILE": str(TMP),
        "PYTHONHOME": str(TMP / "missing"),
        "NANO_LEAN": str(TMP / "missing/lean.exe"),
        "ELAN_HOME": str(TMP / "missing/elan"),
        "TEMP": str(TMP),
        "TMP": str(TMP),
        "TMPDIR": str(TMP),
        "PYTHONPATH": str(TMP / "missing"),
    }

    def run(args, workdir=dest, expected=0):
        result = subprocess.run(
            args,
            cwd=workdir,
            env=env,
            capture_output=True,
            timeout=660,
            creationflags=subprocess.CREATE_NO_WINDOW,
        )
        out = (result.stdout + result.stderr).decode("utf8", "replace")
        print(out[:1400], flush=True)
        if result.returncode != expected:
            raise RuntimeError(f"Exit {result.returncode}, expected {expected}, {args}")
        return out

    cli = [env["COMSPEC"], "/d", "/c", "nano.cmd"]
    run([*cli, "doctor"])
    run(
        [
            *cli,
            "prove",
            "--file",
            "examples/mod.txt",
            "--warm",
            "--timeout",
            "5",
            "--output",
            "outputs/demo.lean",
        ]
    )
    if ":= by" not in (dest / "outputs/demo.lean").read_text(encoding="utf8"):
        raise RuntimeError("Expected a checked proof")
    if kind == "std":
        run([*cli, "prove", "--mathlib", "--file", "examples/mod.txt"], expected=2)
    run([dest / "NanoLean.exe", "--self-test"], TMP)
    print(kind, "native GUI self-test and CLI passed on isolated PATH", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("std", "full"))
    parser.add_argument("--dest", type=Path, help="Fresh project-local extraction directory")
    parser.add_argument("--retest", action="store_true", help="Retest a previous extraction")
    args = parser.parse_args()
    TMP.mkdir(exist_ok=True)
    if args.retest and not args.dest:
        parser.error("--retest requires --dest")
    folder = (
        (ROOT / args.dest).resolve()
        if args.dest
        else Path(tempfile.mkdtemp(dir=TMP, prefix="中文 解压测试 "))
    )
    if not folder.is_relative_to(ROOT) or folder == ROOT:
        parser.error("Extract only inside this project")
    if not args.retest:
        unpack(args.kind, folder)
    verify(folder, args.kind)
