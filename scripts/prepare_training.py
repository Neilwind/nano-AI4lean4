"""Read Lean's own arithmetic theorems using its parser. No network or pip required."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "data" / "train"
VERSION = "4.36.0"
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
BASE = f"https://github.com/leanprover/lean4/tree/{COMMIT}"
DEFAULT_HOME = Path.home() / ".elan" / "toolchains" / f"leanprover--lean4---v{VERSION}"

# Explicit selection excludes internal tactic code and unrelated functions, e.g. toString.
MODULES = {
    "Nat": """Basic Compare Coprime Div.Basic Div.Lemmas Dvd Gcd Lcm Lemmas Log2
        MinMax Mod Power2.Basic Power2.Lemmas PowMod Sqrt.Lemmas""",
    "Int": """Basic Compare DivMod.Basic DivMod.Bootstrap DivMod.Lemmas DivMod.Pow
        Gcd Lemmas LemmasAux Order Pow""",
    "Rat": "Basic Lemmas",
}

# Syntax positions identify theorem boundaries, even with comments or nested ':='.
# Validate the resolved, public constant against the exact source module. No source
# command is evaluated, and no file is written by Lean.
PARSER = r'''
import Lean.Elab.Command
import Lean.Parser.Module
open Lean Parser

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := System.FilePath.mk (← IO.getEnv "NANO_LEAN_SRC").get!
  for (ns, mod) in __MODULES__ do
    let source := mod.replace "." "/" ++ ".lean"
    let text := (← IO.FS.readFile (root / source)).crlfToLf
    let ctx := mkInputContext text source
    let (_, initial, _) ← parseHeader ctx
    let mut state := initial
    repeat
      let (cmd, next, msgs) := parseCommand ctx { env := env, options := {} } state {}
      state := next
      if isTerminalCommand cmd then break
      if msgs.hasErrors || !cmd.isOfKind ``Command.declaration then continue
      let d := cmd[1]
      unless d.isOfKind ``Command.«theorem» && d[3].isOfKind ``Command.declValSimple do
        continue
      if d.hasMissing || d[3].getTailPos? != d[3][1].getTailPos? then continue
      let name := ns.toName ++ d[1][0].getId
      let some idx := env.getModuleIdxFor? name | continue
      if env.header.moduleNames[idx.toNat]!.toString != mod then continue
      let some info := env.find? name | continue
      unless info.isTheorem do continue
      let start := d.getPos?.get!
      let statement := (ctx.substring start d[2].getTailPos?.get!).toString
      let body := d[3][1]
      let rhs := (ctx.substring body.getPos?.get! body.getTailPos?.get!).toString
      let tactic := body.isOfKind ``Term.byTactic
      if !tactic && rhs.contains "\n" then continue
      let proof := if tactic then rhs else if rhs == "rfl" then "by rfl" else "by exact " ++ rhs
      let code := statement ++ " := " ++ proof
      unless (runParserCategory env `command code).isOk do continue
      let fields : List (String × Json) := [
        ("id", toJson name.toString), ("statement", toJson statement), ("proof", toJson proof),
        ("proof_kind", toJson (if tactic then "tactic" else "term")),
        ("source", toJson ("src/lean/" ++ source)), ("line", toJson (ctx.fileMap.toPosition start).line)]
      IO.println (Json.mkObj fields).compress
'''


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def extract(home: Path) -> list[dict]:
    lean = home / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    tmp = ROOT / ".tmp"
    tmp.mkdir(exist_ok=True)
    env = dict(os.environ, TEMP=str(tmp), TMP=str(tmp), TMPDIR=str(tmp),
               NANO_LEAN_SRC=str(home / "src" / "lean"), LEAN_SYSROOT=str(home))
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)

    def run(*args: str, source: str = "") -> str:
        proc = subprocess.run([str(lean), *args], cwd=ROOT, env=env, timeout=240,
                              input=source.encode(), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        out = proc.stdout.decode()
        if proc.returncode:
            raise RuntimeError(proc.stderr.decode(errors="replace") + out[-1600:])
        return out

    if COMMIT not in run("--version"):
        raise SystemExit(f"Use the official Lean {VERSION} toolchain with --lean-home.")
    pairs = [f'("{ns}", "Init.Data.{ns}.{m}")'
             for ns, modules in MODULES.items() for m in modules.split()]
    out = run("--stdin", source=PARSER.replace("__MODULES__", "#[" + ", ".join(pairs) + "]"))
    rows = []
    seen = set()
    for line in out.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        if re.search(r"\b(sorry|admit|sorryAx|native_decide)\b", row["proof"] + row["statement"]):
            continue
        if row["id"] in seen:
            raise ValueError(f"Duplicate theorem {row['id']}")
        seen.add(row["id"])
        rows.append(row)
    if len(rows) < 1000:
        raise ValueError("Unexpectedly few arithmetic samples. Check the source files and parser.")
    return rows


def describe(home: Path, rows: list[dict], digest: str) -> str:
    files = Counter(row["source"] for row in rows)
    kinds = Counter(row["proof_kind"] for row in rows)
    domains = Counter(row["id"].partition(".")[0] for row in rows)
    text = f"""# Lean 4 算术策略训练集

`lean_train.jsonl` 收录 {len(rows)} 条已发表的定理片段，含自然数 {domains['Nat']} 条、整数 {domains['Int']} 条、有理数 {domains['Rat']} 条。
从 [Lean {VERSION} 源码]({BASE}/src/lean/Init/Data) 的 {len(files)} 个算术模块提取，包含整除、同余运算、最大公约数、乘方与不等式等。
固定提交为 `{COMMIT}`，生成文件的 SHA-256 为 `{digest}`。

## 离线重建

在项目根目录运行 `python scripts/prepare_training.py --check` 可重新提取并比对现有数据和说明。去掉 `--check` 可重新生成。
脚本默认读取当前用户已经安装的官方 Lean {VERSION}，也可用 `--lean-home 路径` 指定同时包含 `bin`、`src/lean` 和 `LICENSE` 的发行包根目录。
只用 Python 标准库和 Lean，自行调用具体的 Lean 可执行文件，无需启动 elan 或下载依赖。

## 格式与适用范围

每行一个 UTF-8 JSON 对象。`id` 是完整常量名，`statement` 是去掉属性与修饰符的定理声明，`proof` 是以 `by` 开头的证明。
`source` 与 `line` 指向该提交下的原文件和起始行号，行号从 1 开始。
`proof_kind` 为 `tactic` 的 {kinds['tactic']} 条保留原策略，另有 {kinds['term']} 条单行证明项标为 `term`，其中 `rfl` 转为 `by rfl`，其余转为 `by exact 项`。
提取器使用 Lean 语法树辨认声明及证明边界，核对编译库中相同名称的定理及其所在模块，再对转换后的声明做语法解析。
只保留语法解析成功的简单赋值声明。跳过方程式、多行证明项、带附加终止说明或局部定义的声明，并排除 `sorry`、`admit` 等占位符。

这些片段用于学习策略分布。它们保留原文件中依赖命名空间、局部变量和记号的写法，未逐条恢复上下文或单独重验。
评测必须使用独立的题目。直接用这些命题测试会使证明器有机会引用标准库中的同名答案。

## 来源与版权

下表列出有样本的原文件，文件散列按 LF 换行计算。源代码的版权、作者署名和 Apache 2.0 许可文本附后。
本项目对源码做了摘录、筛选、格式转化及上述证明项改写。

| 源文件 | 样本 | SHA-256 |
| --- | ---: | --- |
"""
    notices = {}
    for path, count in sorted(files.items()):
        raw = (home / path).read_bytes().replace(b"\r\n", b"\n")
        text += f"| `{path}` | {count} | `{sha256(raw)}` |\n"
        header = raw.decode().split("-/", 1)[0].removeprefix("/-").strip()
        notices.setdefault(header, []).append(path.removeprefix("src/lean/Init/Data/"))
    for header, paths in notices.items():
        text += "\n" + "、".join(f"`{path}`" for path in paths) + "\n\n```text\n" + header + "\n```\n"
    license_text = (home / "LICENSE").read_text(encoding="utf-8").strip()
    return text + f"\n## 发行包 LICENSE 原文\n\n```text\n{license_text}\n```\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-home", type=Path, default=DEFAULT_HOME)
    parser.add_argument("--check", action="store_true", help="Compare without overwriting outputs.")
    args = parser.parse_args()
    home = args.lean_home.resolve()
    rows = extract(home)
    data = "".join(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n" for row in rows).encode()
    digest = sha256(data)
    docs = describe(home, rows, digest).encode()
    if not args.check:
        DEST.mkdir(parents=True, exist_ok=True)
    for path, content in [(DEST / "lean_train.jsonl", data), (DEST / "README.md", docs)]:
        if args.check:
            if path.read_bytes() != content:
                sys.exit(f"Content mismatch: {path.name}")
        else:
            path.write_bytes(content)
    print(f"{len(rows)} examples, SHA-256 {digest}")


if __name__ == "__main__":
    main()
