"""Offline checks for an extracted portable folder or a source checkout."""

from __future__ import annotations

import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from time import perf_counter
import tempfile

from .engine import Prover
from .runtime import NATIVE, NO_WINDOW, PORTABLE, ROOT, TMP, VERSION, local_env, toolchain


def desktop_check():
    """Exercise the real frontend while hidden. No desktop automation or clipboard access."""
    import gui

    root = gui.tk.Tk()
    root.withdraw()
    app = gui.ProofWindow(root)
    ok = False
    limit = perf_counter() + 320

    def poll():
        nonlocal ok
        if app.phase in ("ready", "unavailable") or perf_counter() > limit:
            ok = app.phase == "ready" and "theorem add_bound" in app.code and ":= by" in app.code
            app.close()
        else:
            root.after(60, poll)

    try:
        app.seconds.delete(0, "end")
        app.seconds.insert(0, "10")
        app.submit()
        root.after(100, poll)
        root.mainloop()
    finally:
        app.stopping.set()
        app.jobs.put(None)
        app.thread.join()
    if not ok:
        raise RuntimeError("桌面首题未通过。请运行 nano.cmd doctor 检查解压目录和运行库。")


def smoke(mathlib):
    start = perf_counter()
    p = Prover(mathlib=mathlib)
    try:
        p.start()
        warm = perf_counter() - start
        statement = (
            "theorem sample_real (x : ℝ) : (x+1)^2 = x^2 + 2*x + 1"
            if mathlib
            else "theorem sample_nat (a b : Nat) (h : a ≤ b) : a + 3 ≤ b + 3"
        )
        r = p.prove(statement, timeout=10)
        if not r["passed"] or not r["code"] or not isinstance(r.get("axioms"), list):
            raise RuntimeError(r["error"] or "未能核验内置示例")
        if p.checker.check(
            "negative_check", "theorem negative_check : 1 = 2 := by rfl", perf_counter() + 5
        )["ok"]:
            raise RuntimeError("错误命题未被拒绝")
        return f"预热 {warm:.1f} 秒，证明 {r['elapsed_ms']:.0f} 毫秒，已拒绝错误命题"
    finally:
        p.close()


def check(desktop=False):
    try:
        TMP.mkdir(parents=True, exist_ok=True)
        for key in ("TEMP", "TMP", "TMPDIR"):
            os.environ[key] = str(TMP)
        if desktop:
            desktop_check()
            print("桌面启动、排队和首题核验通过。", flush=True)
            return 0
        with tempfile.NamedTemporaryFile(dir=TMP):
            pass
        print("NanoLean 离线自检", flush=True)
        if PORTABLE:
            manifest = json.loads((ROOT / "portable.json").read_text(encoding="utf8"))
            if Path(sys.executable).resolve().parent != (ROOT / "runtime/python").resolve():
                raise RuntimeError("请通过便携包内的 nano.cmd 运行自检。")
            if not NATIVE.is_file():
                raise RuntimeError("缺少 Worker.exe，请重新解压。")
            full = manifest["mathlib"]
        else:
            full = (ROOT / "vendor/mathlib.json").is_file()
        print("✓ 可写目录，Python", platform.python_version(), flush=True)
        try:
            import tkinter as tk

            ui = tk.Tcl()
            print("✓ Tcl", ui.eval("info patchlevel"), "Tk", tk.TkVersion, flush=True)
        except (ImportError, RuntimeError) as exc:
            if PORTABLE:
                raise
            print("桌面组件不可用，可用命令行。", exc, flush=True)
        binary = toolchain()
        version = subprocess.check_output(
            [binary, "--version"],
            env=local_env(binary),
            creationflags=NO_WINDOW,
            timeout=12,
            text=True,
            encoding="utf8",
        )
        if VERSION.split(":v")[-1] + "," not in version:
            raise RuntimeError(f"需要 {VERSION}，检测到 {version.strip()}")
        print("✓", version.strip(), flush=True)
        print("检查 Std 和本地策略模型…", flush=True)
        print("✓ Std", smoke(False), flush=True)
        if full:
            print("检查 Mathlib，首次加载可能需要几分钟，请等待…", flush=True)
            print("✓ Mathlib", smoke(True), flush=True)
        else:
            print("精简版包含 Std。实数和素数请使用 Full 完整版。", flush=True)
        print("自检通过。可启动桌面，或用 nano.cmd shell 连续输入命题。", flush=True)
        return 0
    except Exception as exc:
        print("自检失败。", exc or type(exc).__name__, file=sys.stderr, flush=True)
        if PORTABLE:
            print("请完整解压到较短的可写路径。请勿只移动 exe 或在压缩包中直接运行。", file=sys.stderr)
        else:
            print(
                "请检查 Python、Lean 4.36.0 和本地 Mathlib。也可以使用已配齐依赖的便携包。",
                file=sys.stderr,
            )
        return 1
