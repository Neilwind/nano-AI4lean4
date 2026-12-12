"""Offline Tk frontend. Only the worker thread owns the Lean process."""

import sys

sys.dont_write_bytecode = True

import json
import math
import os
from pathlib import Path
from queue import Empty, Queue
import re
from threading import Event, Thread
from time import perf_counter
import tkinter as tk
from tkinter.scrolledtext import ScrolledText


EXAMPLES = (
    ("线性不等式", "theorem add_bound (a b : Nat) (h : a ≤ b) : a + 3 ≤ b + 3"),
    ("乘法交换律", "theorem swap_product (a b : Nat) : a * b = b * a"),
    ("求余数", "theorem remainder : (2026 : Nat) % 7 = 3"),
    ("实数平方", "theorem square_sum (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2"),
)
REHEAT = {"timeout", "error"}
BG, WHITE, INK, MUTED = "#f1f5f8", "#ffffff", "#142c42", "#52677c"
LINE, LIGHT, ACCENT, GREEN = "#d8e3eb", "#edf4fa", "#175bb5", "#087557"
RED, AMBER = "#b5393b", "#905509"
FONT = "Microsoft YaHei UI"
ROOT = Path(__file__).resolve().parent


def mathlib_available(root=ROOT):
    """Check the bundled search paths and entry points without starting Lean."""
    try:
        config = json.loads((root / "vendor/mathlib.json").read_text(encoding="utf-8"))
        paths = [root / item for item in config["paths"]]
        modules = config["modules"]
        if not paths or not modules or not all(p.is_dir() for p in paths):
            return False
        return all(any((p / (name.replace(".", "/") + ".olean")).is_file() for p in paths)
                   for name in modules)
    except (OSError, ValueError, KeyError, AttributeError, TypeError):
        return False


def requires_mathlib(text):
    return bool(re.search(r"ℝ|\b(?:Real|NNReal|Nat\.Prime|Finset)\b", text))


def run_worker(jobs, events, stopping):
    """Serialize all session changes, searches and recovery outside Tk."""
    prover = None
    try:
        while (job := jobs.get()) is not None:
            if stopping.is_set():
                break
            if job[0] == "prove":
                _, statement, seconds = job
                started = perf_counter()
                try:
                    result = prover.prove(statement, timeout=seconds)
                except Exception as exc:
                    result = dict(status="error", error=str(exc), attempts=0,
                                  elapsed_ms=(perf_counter() - started) * 1000)
                events.put(("result", result))
                if result["status"] not in REHEAT or stopping.is_set():
                    continue
                # The engine closed Lean. Reuse its policy and configuration.
            try:
                if job[0] == "start":
                    if prover is not None:
                        prover.close()
                        prover = None
                    from src.engine import Prover

                    prover = Prover(mathlib=job[1])
                prover.start()
            except Exception as exc:
                events.put(("recovery_error" if job[0] == "prove" else "startup_error", str(exc)))
            else:
                events.put(("ready", None))
    finally:
        if prover is not None:
            prover.close()


def label(parent, text="", size=10, color=INK, bold=False):
    return tk.Label(parent, text=text, bg=parent["bg"], fg=color, anchor="w",
                    font=(FONT, size, "bold" if bold else "normal"))


def button(parent, caption, command, primary=False):
    bg, fg = (ACCENT, WHITE) if primary else (LIGHT, ACCENT)
    return tk.Button(parent, text=caption, command=command, font=(FONT, 10, "bold"),
                     bg=bg, fg=fg, activebackground="#12488f" if primary else "#dceafa",
                     activeforeground=fg, disabledforeground="#a3bfdc" if primary else "#7a8da0",
                     relief="flat", borderwidth=0, cursor="hand2", padx=13, pady=6)


def editor(parent, height, readonly=False):
    field = ScrolledText(parent, height=height, width=40, font=("Consolas", 12),
                         padx=12, pady=10, spacing1=2, spacing3=2, wrap="char",
                         bg="#f8fafc" if readonly else WHITE, fg=INK,
                         selectbackground="#bddafb", selectforeground=INK,
                         insertbackground=ACCENT, highlightthickness=1,
                         highlightcolor=ACCENT, highlightbackground=LINE,
                         relief="flat", undo=not readonly, exportselection=False)
    field.pack(fill="both", expand=True, pady=12)

    def select_all(_event):
        field.tag_add("sel", "1.0", "end-1c")
        return "break"

    field.bind("<Control-a>", select_all)
    if readonly:
        field.configure(state="disabled")
    return field


class ProofWindow:
    def __init__(self, root):
        self.root = root
        self.phase, self.mode = "init", "Std"
        self.pending = None
        self.loading_mode = None
        self.has_mathlib = mathlib_available()
        self.stopping = Event()
        self.events, self.jobs = Queue(), Queue()
        self.code = ""
        root.title("nano-AI4lean4 · 本地证明器")
        root.configure(bg=BG)
        root.minsize(780, 565)
        root.geometry("960x730")
        root.columnconfigure(0, weight=1)
        root.rowconfigure(1, weight=2)
        root.rowconfigure(2, weight=3)

        header = tk.Frame(root, bg=BG)
        header.grid(row=0, column=0, sticky="ew", padx=24, pady=(16, 12))
        label(header, "Lean 4 证明器", 18, bold=True).pack(side="left")
        label(header, "CPU  ·  离线", color=MUTED).pack(side="left", padx=15)
        self.modes = {}
        for name, title in (("Std", "Std · 整数"), ("Mathlib", "Mathlib · 实数")):
            toggle = button(header, title, lambda mode=name: self.start(mode))
            toggle.pack(side="left", padx=1)
            self.modes[name] = toggle
        self.connection = label(header, color=AMBER)
        self.connection.pack(side="right")

        def panel(row):
            card = tk.Frame(root, bg=WHITE, padx=18, pady=14,
                            highlightthickness=1, highlightbackground=LINE)
            card.grid(row=row, column=0, sticky="nsew", padx=24, pady=(0, 16))
            top, bottom = tk.Frame(card, bg=WHITE), tk.Frame(card, bg=WHITE)
            top.pack(side="top", fill="x")
            bottom.pack(side="bottom", fill="x")
            return card, top, bottom

        card, top, bottom = panel(1)
        label(top, "输入命题", 12, bold=True).pack(side="left")
        self.examples = []
        for title, example in reversed(EXAMPLES):
            item = button(top, title, lambda text=example: self.load_example(text))
            item.pack(side="right", padx=(6, 0))
            self.examples.append(item)
        label(top, "示例", color=MUTED).pack(side="right", padx=5)
        self.input = editor(card, 4)
        label(bottom, "单题时限", color=MUTED).pack(side="left")
        self.seconds = tk.Entry(bottom, width=7, justify="center", font=("Consolas", 12),
                                fg=INK, relief="flat", highlightthickness=1,
                                highlightbackground=LINE, highlightcolor=ACCENT)
        self.seconds.insert(0, "2")
        self.seconds.pack(side="left", padx=8, ipady=4)
        label(bottom, "秒", color=MUTED).pack(side="left")
        self.generate = button(bottom, "生成证明    Ctrl+Enter", self.activate, primary=True)
        self.generate.pack(side="right")
        label(bottom, "输入 Lean 4 命题，写到结论即可。", 9, MUTED).pack(side="right", padx=12)

        card, top, bottom = panel(2)
        label(top, "证明结果", 12, bold=True).pack(side="left")
        self.status = label(top, bold=True)
        self.status.pack(side="left", padx=14)
        self.metrics = label(top, color=MUTED)
        self.metrics.pack(side="right")
        self.output = editor(card, 6, readonly=True)
        self.copy = button(bottom, "复制源码", self.copy_code)
        self.copy.pack(side="right")
        self.detail = label(bottom, color=MUTED, size=9)
        self.detail.pack(side="left")

        self.load_example(EXAMPLES[0][1])
        self.input.edit_reset()
        self.input.bind("<<Modified>>", self.changed)
        root.bind("<Control-Return>", self.submit)
        self.input.bind("<Control-Return>", self.submit)
        root.protocol("WM_DELETE_WINDOW", self.close)
        self.thread = Thread(target=run_worker, args=(self.jobs, self.events, self.stopping))
        self.thread.start()
        self.start()
        self.poll()
        self.input.focus_set()

    def start(self, mode=None):
        if self.phase not in ("init", "ready", "unavailable", "warming"):
            return
        if mode == "Mathlib" and not self.has_mathlib:
            self.show_missing_mathlib()
            return
        if mode == self.mode and self.phase != "unavailable":
            return
        self.mode = mode or self.mode
        self.set_phase("warming")
        self.show_hint()
        # Changing the selection during startup replaces the requested mode.
        # Let the running import finish before touching the serial worker.
        if not self.loading_mode:
            self.begin_import()

    def begin_import(self):
        self.loading_mode = self.mode
        self.warm_started = perf_counter()
        self.jobs.put(("start", self.mode == "Mathlib"))

    def show_missing_mathlib(self):
        self.display("需要 Mathlib", AMBER,
                     "当前目录没有完整的 Mathlib 文件。请解压并启动包含 Mathlib 的完整版。\n\n"
                     "也可以选择上方的「线性不等式」「乘法交换律」或「求余数」，直接用 Std 证明。")

    def show_hint(self):
        if self.mode == "Mathlib":
            info = "Mathlib 支持实数、素数等命题。首次加载可能需要几分钟，期间可以提交。"
        else:
            info = "预填的示例可以直接证明。也可以换成自己的 Lean 4 命题。"
        self.display("等待生成", MUTED, info + "\n\n点击「生成证明」或按 Ctrl+Enter。加载期间也可提交。")

    def set_phase(self, phase):
        self.phase = phase
        idle = phase in ("ready", "unavailable", "warming")
        for name, toggle in self.modes.items():
            selected = name == self.mode
            toggle.configure(state="normal" if idle and not selected else "disabled",
                             bg=ACCENT if selected else WHITE,
                             disabledforeground=WHITE if selected else MUTED)
        for item in self.examples:
            item.configure(state="normal" if idle else "disabled")
        for widget in (self.input, self.seconds):
            widget.configure(state="normal" if idle else "disabled")
        self.generate.configure(state="normal" if idle or phase == "queued" else "disabled",
                                text={"unavailable": "重新启动", "queued": "取消排队"}.get(
                                    phase, "生成证明    Ctrl+Enter"))
        text, color = {
            "warming": (f"正在加载 {self.mode}", AMBER),
            "queued": ("已排队", AMBER),
            "ready": (f"{self.mode} 已就绪", GREEN),
            "proving": ("正在核验", ACCENT),
            "unavailable": (f"{self.mode} 启动失败", RED),
            "closing": ("正在关闭 Lean…", AMBER),
        }[phase]
        self.connection.configure(text="●  " + text, fg=color)

    def display(self, title="等待生成", color=MUTED, content="", detail="", metrics="", code=""):
        self.status.configure(text=title, fg=color)
        self.detail.configure(text=detail)
        self.metrics.configure(text=metrics)
        self.output.configure(state="normal")
        self.output.delete("1.0", "end")
        self.output.insert("1.0", content)
        self.output.configure(state="disabled")
        self.code = code
        self.copy.configure(state="normal" if code else "disabled", text="复制源码")

    def load_example(self, text):
        self.input.edit_separator()
        self.input.delete("1.0", "end")
        self.input.insert("1.0", text)
        self.input.edit_separator()
        self.input.edit_modified(False)
        self.input.focus_set()
        self.show_hint()
        self.start("Mathlib" if requires_mathlib(text) else "Std")

    def changed(self, _event):
        if self.input.edit_modified():
            self.input.edit_modified(False)
            if self.phase in ("ready", "warming"):
                self.display()
                if self.mode == "Std" and requires_mathlib(self.input.get("1.0", "end-1c")):
                    self.start("Mathlib")

    def copy_code(self):
        if self.code:
            self.root.clipboard_clear()
            self.root.clipboard_append(self.code)
            self.copy.configure(text="已复制")

    def activate(self):
        if self.phase == "unavailable":
            self.start()
        elif self.phase == "queued":
            self.pending = None
            self.set_phase("warming")
            self.show_hint()
        else:
            self.submit()

    def submit(self, _event=None):
        if self.phase not in ("warming", "ready"):
            return "break"
        statement = self.input.get("1.0", "end-1c").strip()
        try:
            timeout = float(self.seconds.get())
        except ValueError:
            timeout = 0
        if not math.isfinite(timeout) or not 0 < timeout <= 3600:
            self.display("时限无效", RED, "请输入大于 0 且不超过 3600 的秒数，例如 2 或 0.5。")
            self.seconds.focus_set()
        elif not statement:
            self.display("命题为空", RED, "请输入 Lean 4 命题，或选择上方示例。")
            self.input.focus_set()
        else:
            if self.mode == "Std" and requires_mathlib(statement):
                self.start("Mathlib")
                if self.mode != "Mathlib":
                    return "break"
            if self.phase == "warming":
                self.pending = (statement, timeout)
                self.set_phase("queued")
                self.display("已排队", ACCENT,
                             f"{self.mode} 就绪后将自动开始本次证明。点击「取消排队」可返回编辑。",
                             f"本题时限 {timeout:g} 秒，加载时间不计入。")
            else:
                self.prove(statement, timeout)
        return "break"

    def prove(self, statement, timeout):
        self.set_phase("proving")
        self.display("正在搜索并核验", ACCENT, detail=f"本题时限 {timeout:g} 秒，超时计为失败。")
        self.started = perf_counter()
        self.jobs.put(("prove", statement, timeout))

    def finish(self, result):
        elapsed = result.get("elapsed_ms", (perf_counter() - self.started) * 1000)
        metrics = f"{elapsed:.1f} ms    ·    尝试 {result.get('attempts', 0)} 次"
        status = result.get("status")
        self.set_phase("warming" if status in REHEAT else "ready")
        if status in REHEAT:
            self.loading_mode = self.mode
            self.warm_started = perf_counter()
        if status == "proved" and result.get("code"):
            deps = "、".join(result.get("axioms", [])) or "无"
            self.display("Lean 核验通过", GREEN, result["code"], f"公理依赖  {deps}",
                         metrics, result["code"])
            return
        title, message = {
            "timeout": ("超时，判定失败", "本题已停止计算。重新预热 Lean 的时间不计入下一题。"),
            "failed": ("未找到证明", "当前候选未能证明该命题。"),
            "invalid": ("命题无效", "请检查声明、变量类型和 Lean 语法。"),
        }.get(status, ("运行出错", "此次核验未能完成。"))
        reason = result.get("error") if status != "timeout" else ""
        self.display(title, AMBER if status == "timeout" else RED,
                     message + (f"\n\n{reason}" if reason else ""), metrics=metrics)

    def poll(self):
        if self.phase == "closing":
            if not self.thread.is_alive():
                self.root.destroy()
                return
        else:
            try:
                while True:
                    kind, data = self.events.get_nowait()
                    if kind == "result":
                        self.finish(data)
                    elif self.loading_mode != self.mode:
                        self.begin_import()
                    elif kind == "ready":
                        self.loading_mode = None
                        if self.pending:
                            request, self.pending = self.pending, None
                            self.prove(*request)
                        else:
                            self.set_phase("ready")
                    elif kind in ("startup_error", "recovery_error"):
                        self.loading_mode = self.pending = None
                        self.set_phase("unavailable")
                        reason = data or "Lean 启动超时，请检查本地环境。"
                        help_text = "请确认已完整解压到可写文件夹，再点击「重新启动」。"
                        if self.mode == "Mathlib":
                            help_text += "也可切换到 Std 继续证明整数题。"
                        title = "重新加载失败" if kind == "recovery_error" else "启动失败"
                        self.display(title, RED, help_text + "\n\n" + reason)
            except Empty:
                pass
            if self.phase == "proving":
                self.metrics.configure(text=f"已用 {perf_counter() - self.started:.2f} 秒")
            elif self.loading_mode:
                elapsed = int(perf_counter() - self.warm_started)
                action = "加载" if self.mode == self.loading_mode else "即将切换至"
                self.connection.configure(text=f"●  {action} {self.mode} · {elapsed} 秒")
        self.root.after(50, self.poll)

    def close(self):
        if self.phase != "closing":
            self.set_phase("closing")
            self.stopping.set()
            self.jobs.put(None)


def main():
    os.chdir(Path(__file__).resolve().parent)
    temp = Path.cwd() / ".tmp"
    temp.mkdir(exist_ok=True)
    for key in ("TEMP", "TMP", "TMPDIR"):
        os.environ[key] = str(temp)
    root = tk.Tk()
    app = ProofWindow(root)
    try:
        root.mainloop()
    finally:
        app.stopping.set()
        app.jobs.put(None)
        app.thread.join()


if __name__ == "__main__":
    main()
