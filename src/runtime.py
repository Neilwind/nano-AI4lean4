"""Local toolchain discovery and a deadline-aware JSON-lines pipe to Lean."""
from __future__ import annotations

import json
import os
from pathlib import Path
from queue import Empty, Queue
import shutil
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
TMP = ROOT / ".tmp"
VERSION = (ROOT / "lean-toolchain").read_text().strip()
EXE = ".exe" if os.name == "nt" else ""
WORKER = ROOT / "src/Worker.lean"
NATIVE = ROOT / "build" / ("Worker" + EXE)
PORTABLE = (ROOT / "portable.json").is_file()
PROJECT = ROOT.parent if PORTABLE else ROOT
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)


def toolchain() -> Path:
    if PORTABLE:
        # A portable installation must never silently depend on a system-wide elan.
        binary = ROOT / "runtime/lean/bin/lean.exe"
        if not binary.is_file():
            raise RuntimeError("缺少便携版 Lean，请把整个压缩包解压到同一个文件夹。")
        return binary
    # Avoid invoking the elan proxy. It might fetch a missing toolchain automatically.
    name = VERSION.replace("/", "--").replace(":", "---")
    elan = Path(os.getenv("ELAN_HOME", Path.home() / ".elan"))
    binary = elan / "toolchains" / name / "bin" / ("lean" + EXE)
    if "NANO_LEAN" in os.environ:
        binary = Path(os.environ["NANO_LEAN"]).resolve()
    elif not binary.is_file():
        binary = Path(shutil.which("lean") or "missing")
        if binary.resolve().parent == (elan / "bin").resolve():
            raise RuntimeError(f"请预先安装 {VERSION}，或用 NANO_LEAN 指定 lean 可执行文件。")
    if not binary.is_file():
        raise RuntimeError(f"没有找到 {VERSION}")
    return binary.resolve()


def local_env(lean: Path, paths=()):
    TMP.mkdir(exist_ok=True)
    env = os.environ.copy()
    env.update(TEMP=str(TMP), TMP=str(TMP), TMPDIR=str(TMP),
               LEAN_SYSROOT=str(lean.parents[1]),
               PATH=str(lean.parent) + os.pathsep + env.get("PATH", ""),
               LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="2")
    return env


def build():
    """Compile with the local distribution's own C backend and shared runtime."""
    lean = toolchain()
    env = local_env(lean)
    NATIVE.parent.mkdir(exist_ok=True)
    c = TMP / "Worker.c"
    subprocess.run([lean, "-c", c, WORKER], cwd=ROOT, env=env, check=True)
    flags = []
    if os.name == "nt":
        # Lean's headers use __FILE__. Keep the developer's home directory out
        # of the executable, including when clang changes path separators.
        for path, alias in ((ROOT, "project"), (lean.parents[1], "lean4")):
            for prefix in dict.fromkeys((str(path), path.as_posix())):
                flags.append(f"-ffile-prefix-map={prefix}={alias}")
        flags.extend(("-Wl,--no-insert-timestamp", "-s"))
    subprocess.run([lean.with_name("leanc" + EXE), "-O2", "-leanshared", *flags, "-o", NATIVE, c],
                   cwd=ROOT, env=env, check=True)


def _reader(pipe, lines):
    try:
        for line in pipe:
            lines.put(line.decode("utf-8", errors="replace").strip())
    finally:
        lines.put(None)
        pipe.close()


class Checker:
    def __init__(self, modules=("Std",), paths=()):
        self.modules = list(dict.fromkeys(["Init", *modules]))
        self.paths = paths
        self.process = None

    def _receive(self, deadline):
        try:
            line = self.lines.get(timeout=max(0, deadline - time.perf_counter()))
        except Empty:
            raise TimeoutError from None
        if time.perf_counter() >= deadline:
            raise TimeoutError
        if line is None:
            raise RuntimeError("Lean 核验进程已退出")
        return line

    def start(self, deadline=None):
        if self.process is not None and self.process.poll() is None:
            return
        if deadline is None:
            # Freshly extracted runtimes may take longer on first access. This only
            # applies to preheating. A passed-in cold proof deadline always wins.
            deadline = time.perf_counter() + (300 if PORTABLE else 90)
        if time.perf_counter() >= deadline:
            raise TimeoutError
        lean = toolchain()
        if PORTABLE and not NATIVE.is_file():
            raise RuntimeError("缺少 app/build/Worker.exe。请重新完整解压便携包。")
        use_native = PORTABLE or (NATIVE.exists() and NATIVE.stat().st_mtime_ns >= WORKER.stat().st_mtime_ns)
        cmd = [NATIVE] if use_native else [lean, "-j2", "--run", WORKER]
        self.lines = Queue()
        self.process = subprocess.Popen([*cmd, *self.modules], cwd=ROOT,
            env=local_env(lean, self.paths), stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, bufsize=-1, creationflags=NO_WINDOW)
        threading.Thread(target=_reader, args=(self.process.stdout, self.lines), daemon=True).start()
        try:
            ready = self._receive(deadline)
            if ready != "READY":
                raise RuntimeError("Lean 启动失败 " + ready)
        except TimeoutError:
            self.close(wait=False)
            raise
        except BaseException:
            self.close()
            raise

    def check(self, name, code, deadline):
        if time.perf_counter() >= deadline:
            raise TimeoutError
        self.start(deadline)
        payload = json.dumps(dict(name=name, code=code), ensure_ascii=False)
        self.process.stdin.write((payload + "\n").encode("utf-8"))
        self.process.stdin.flush()
        row = self._receive(deadline)
        try:
            return json.loads(row)
        except ValueError as exc:
            raise RuntimeError("Lean 通信错误 " + row[:300]) from exc

    def close(self, *, wait=True):
        p, self.process = self.process, None
        if p is not None:
            if p.poll() is None:
                p.kill()
            p.stdin.close()
            if wait:
                p.wait()
            else:
                # Request termination immediately. Windows can take a while to unmap Mathlib.
                threading.Thread(target=p.wait, daemon=True).start()
