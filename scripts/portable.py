"""Build two offline Windows x64 distributions without copying any user input or logs."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.runtime import NATIVE, TMP, VERSION, build, local_env, toolchain

CACHE = TMP / "portable"
DIST = ROOT / "dist"
PYTHON = ROOT / "runtime/python"
CONFIG = ROOT / "vendor/mathlib.json"
TOP = "app/"
LEAN = TOP + "runtime/lean/"
MODULES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
BINS = (
    "lean.exe",
    "libInit_shared.dll",
    "libleanshared.dll",
    "libleanshared_1.dll",
    "libleanshared_2.dll",
    "libLake_shared.dll",
    "libc++.dll",
    "zlib1.dll",
)


def digest(path):
    with path.open("rb") as stream:
        return sha256_stream(stream)


def sha256_stream(stream):
    h = sha256()
    for block in iter(lambda: stream.read(2**20), b""):
        h.update(block)
    return h.hexdigest()


def add_modules(z, folder, prefix, libraries=None):
    if not folder.is_dir():
        raise FileNotFoundError(folder)
    count = 0
    for root, dirs, files in os.walk(folder):
        dirs.sort()
        if libraries and Path(root) == folder:
            dirs[:] = [name for name in dirs if name in libraries]
            files = [f for f in files if f.split(".")[0] in libraries]
        for f in sorted(files):
            if not f.endswith(MODULES):
                continue
            path = Path(root) / f
            target = prefix + path.relative_to(folder).as_posix()
            if target in z.NameToInfo:
                raise RuntimeError("Duplicate module " + target)
            z.write(path, target)
            count += int(f.endswith(".olean"))
    if not count:
        raise ValueError(f"Missing compiled modules in {folder}")
    print(folder.name, libraries or prefix, count, "modules", flush=True)


class ReleaseZip(zipfile.ZipFile):
    """Write relative paths and fixed metadata, independent of the build machine."""

    @staticmethod
    def entry(name):
        info = zipfile.ZipInfo(name)
        info.compress_type = zipfile.ZIP_DEFLATED
        info.create_system = 0
        info.external_attr = 0x20
        return info

    def write(self, filename, arcname):
        self.writestr(arcname, Path(filename).read_bytes())

    def writestr(self, name, data):
        super().writestr(self.entry(name), data, compresslevel=2)


def archive(path, mode):
    return ReleaseZip(path, mode)


def check_executable(path):
    data = path.read_bytes().lower()
    for folder in (ROOT, Path.home(), toolchain().parents[1]):
        for prefix in (str(folder), folder.as_posix()):
            if any(prefix.lower().encode(enc) in data for enc in ("utf8", "utf-16-le")):
                raise ValueError(f"Local build path in {path.name}. Do not distribute.")
    if b"\\users\\" in data or b"/users/" in data:
        raise ValueError(f"User directory in {path.name}. Do not distribute.")


def check_lean():
    lean = toolchain()
    output = subprocess.check_output([lean, "--version"], env=local_env(lean), text=True)
    if VERSION.split(":v")[-1] + "," not in output or "x86_64" not in output or "windows" not in output:
        raise RuntimeError("Expected " + VERSION + " x86_64 Windows, got " + output)
    return lean


def prepare(lean, full):
    """Compress the common runtime once. No compiler, headers, source files or Lake caches."""
    root = lean.parents[1]
    CACHE.mkdir(exist_ok=True, parents=True)
    base = CACHE / "std.zip"
    with archive(base, "w") as z:
        for f in BINS:
            z.write(root / "bin" / f, LEAN + "bin/" + f)
        for name in ("LICENSE", "LICENSES"):
            z.write(root / name, LEAN + name)
        add_modules(z, root / "lib/lean", LEAN + "lib/lean/", {"Init", "Std"})
    print("Lean Std payload", base.stat().st_size, flush=True)
    if not full:
        return
    path = CACHE / "full.zip"
    shutil.copyfile(base, path)
    with archive(path, "a") as z:
        add_modules(
            z,
            root / "lib/lean",
            LEAN + "lib/lean/",
            {"Lean", "LeanIR", "Leanc", "LeanChecker", "LeanExport", "Lake", "LakeMain"},
        )
        cfg = json.loads(CONFIG.read_text(encoding="utf8"))
        for location in cfg["paths"]:
            directory = (ROOT / location).resolve()
            if not directory.is_relative_to((ROOT / "vendor").resolve()):
                raise ValueError("Unexpected module location")
            add_modules(z, directory, TOP + "runtime/mathlib/")
        for name in cfg["modules"]:
            if TOP + "runtime/mathlib/" + name.replace(".", "/") + ".olean" not in z.NameToInfo:
                raise ValueError("Missing import: " + name)
        cfg["paths"] = ["runtime/mathlib"]
        z.writestr(TOP + "vendor/mathlib.json", json.dumps(cfg, indent=2))
        for license_path in sorted((ROOT / "vendor/mathlib/LICENSES").glob("*-LICENSE")):
            z.write(license_path, TOP + "licenses/mathlib/" + license_path.name)
        z.write(ROOT / "vendor/mathlib/sources.json", TOP + "licenses/mathlib/sources.json")
    print("Lean Mathlib payload", path.stat().st_size, flush=True)


def make_launcher(lean):
    root = lean.parents[1]
    CACHE.mkdir(exist_ok=True, parents=True)
    env = local_env(lean)
    # The Lean Windows distribution ships clang, lld and Win32 import libraries.
    subprocess.run(
        [
            lean.with_name("clang.exe"),
            "--target=x86_64-w64-windows-gnu",
            "-Oz",
            "-fno-builtin",
            "-fno-stack-protector",
            "-nostdlib",
            "-fuse-ld=lld",
            "-Wl,--subsystem,windows",
            "-Wl,--entry,NanoMain",
            "-Wl,--no-insert-timestamp",
            ROOT / "scripts/launcher.c",
            "-L" + str(root / "lib"),
            "-lkernel32",
            "-luser32",
            "-lshell32",
            "-o",
            CACHE / "NanoLean.exe",
        ],
        env=env,
        cwd=ROOT,
        check=True,
    )


def app_files(kind):
    yield CACHE / "NanoLean.exe", "NanoLean.exe"
    for f in ("nano.cmd", "环境自检.cmd", "examples/mod.txt"):
        yield ROOT / f, f
    if kind == "full":
        yield ROOT / "examples/linear.txt", "examples/linear.txt"
    for f in ("nano.py", "gui.py", "lean-toolchain", "build/Worker.exe", "src/Worker.lean"):
        yield ROOT / f, TOP + f
    names = "__init__ arithmetic construction diagnostics engine evaluation finite intervals linear nt_v3 nt_v4 nt_v5 policy quantized real_extra real_v3 real_v4 real_v5 residues runtime scheduling witness"
    for module in names.split():
        yield ROOT / f"src/{module}.py", TOP + f"src/{module}.py"
    for name in ("base.json", "policy.json", "policy.int8.gz", "costs.json", "lemmas.idx"):
        yield ROOT / "models" / name, TOP + "models/" + name
    for f in ("README.md", "dojo.md", "LICENSE.mathlib4"):
        yield ROOT / "data/train" / f, TOP + "licenses/training/" + f
    yield ROOT / "docs/python_runtime.md", TOP + "licenses/python_runtime.md"
    for p in sorted(PYTHON.rglob("*")):
        if p.is_file():
            yield p, TOP + p.relative_to(ROOT).as_posix()


def check_payload(members):
    # In Lean 4.36 the absence of the signature silently skips the entire IR part.
    paths = set(members)
    missing = [name + ".sig" for name in paths if name.endswith(".ir") and name + ".sig" not in paths]
    if missing:
        raise ValueError(
            f"Incomplete runtime, missing {len(missing)} IR signatures. Rebuild without --reuse."
        )
    for relative in ("lib/lean/Init.olean", "lib/lean/Std.olean", "bin/lean.exe"):
        if LEAN + relative not in paths:
            raise ValueError("Missing runtime file: " + relative)


def release(kind):
    full = kind == "full"
    name = "NanoLean-" + kind.title() + "-win64.zip"
    DIST.mkdir(exist_ok=True)
    dest = DIST / name
    temp = CACHE / (name + ".partial")
    shutil.copyfile(CACHE / (kind + ".zip"), temp)
    tips = (
        (ROOT / "docs/portable.txt")
        .read_text(encoding="utf8")
        .format(
            edition="Full 完整版" if full else "Std 精简版",
            scope=(
                "整数和自然数选 Std。实数、素数等使用 Mathlib，首次加载可能需要几十秒。\n实数示例会自动切换模式。复杂题可以把时限设为 4 秒。"
                if full
                else "精简版支持整数、自然数与基础数论。需要实数、素数等扩展能力时，请解压 Full 完整版。"
            ),
            more=r".\nano.cmd shell --mathlib --timeout 4"
            if full
            else r".\nano.cmd shell --core --timeout 2",
        )
    )
    with archive(temp, "a") as z:
        if any(i.date_time != (1980, 1, 1, 0, 0, 0) for i in z.infolist()):
            raise ValueError("Old cache has local file timestamps. Rebuild without --reuse.")
        check_payload(z.namelist())
        for p, target in app_files(kind):
            if p.is_symlink() or not p.resolve().is_relative_to(ROOT):
                raise ValueError(f"Not a project file: {target}")
            if target.endswith(".cmd"):
                text = p.read_text("ascii").replace("\n", "\r\n")
                z.writestr(target, text.encode("ascii"))
            else:
                z.write(p, target)
        z.writestr("使用说明.txt", tips.replace("\n", "\r\n").encode("utf-8-sig"))
        z.writestr(
            TOP + "portable.json",
            json.dumps(
                {
                    "lean": VERSION,
                    "mathlib": full,
                    "platform": "win64",
                    "entry": "NanoLean.exe",
                    "worker_sha256": digest(NATIVE),
                    "policy_sha256": digest(ROOT / "models/policy.json"),
                },
                indent=2,
            ),
        )
        count = len(z.infolist())
        size = sum(i.file_size for i in z.infolist())
        if count != len(set(x.filename.casefold() for x in z.infolist())):
            raise ValueError("Colliding Windows file names")
        print(name, count, "files", size, "uncompressed bytes", flush=True)
    temp.replace(dest)
    checksum = digest(dest)
    (DIST / (name + ".sha256")).write_text(f"{checksum}  {name}\n", encoding="ascii")
    print(name, dest.stat().st_size, checksum, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--std-only", action="store_true", help="Omit the Mathlib build")
    step = cli.add_mutually_exclusive_group()
    step.add_argument("--prepare", action="store_true", help="Compress only the Lean environments")
    step.add_argument(
        "--reuse", action="store_true", help="Reuse the local precompressed Lean environments"
    )
    args = cli.parse_args()
    lean = check_lean()
    if not args.reuse:
        prepare(lean, not args.std_only)
    if args.prepare:
        return
    subprocess.run(
        [sys.executable, "-B", ROOT / "scripts/portable_python.py", "--check"], check=True, cwd=ROOT
    )
    # Rebuild even when an older, path-bearing worker has a newer file time.
    build()
    make_launcher(lean)
    check_executable(NATIVE)
    check_executable(CACHE / "NanoLean.exe")
    for kind in ["std"] if args.std_only else ["std", "full"]:
        release(kind)


if __name__ == "__main__":
    main()
