"""CPU-only Lean proof search. Run python nano.py --help for entry points."""

from __future__ import annotations
import argparse
import json
import math
import sys
import time

sys.dont_write_bytecode = True

from src.engine import Prover
from src.evaluation import DATASETS, benchmark
from src.policy import COMPACT, MODEL
from src.runtime import ROOT, PROJECT, PORTABLE, build, toolchain, VERSION


def project_file(name):
    path = (PROJECT / name).resolve()
    if not path.is_relative_to(PROJECT) or path == PROJECT:
        raise ValueError("文件路径必须位于项目内。")
    if PORTABLE and path.is_relative_to(ROOT):
        raise ValueError("请使用便携包根目录下的 examples 或 outputs 等目录，避开 app。")
    return path


def show(result, machine):
    if machine:
        print(json.dumps(result, ensure_ascii=False), flush=True)
        return
    if result["passed"]:
        print(result["code"], end="")
    else:
        print(result["error"] or "未在候选范围内找到证明。", file=sys.stderr)
    print(
        f"{result['status']}  ·  {result['elapsed_ms']:.2f} ms  ·  "
        f"{result['attempts']} 次尝试  ·  预热 {result.get('warmup_ms', 0):.1f} ms",
        file=sys.stderr,
        flush=True,
    )


def run_prover(args, model):
    if PORTABLE and args.mathlib and not (ROOT / "vendor/mathlib.json").is_file():
        raise RuntimeError("当前包没有 Mathlib。请完整解压并使用 NanoLean-Full-win64.zip。")
    if args.command == "prove":
        if args.file:
            statement = project_file(args.file).read_text(encoding="utf-8-sig")
        else:
            statement = args.statement if args.statement is not None else sys.stdin.read()
    warm = args.command == "shell" or args.warm
    timeout = args.timeout if args.timeout is not None else (2 if warm else (90 if args.mathlib else 12))
    before = time.perf_counter()
    try:
        prover = Prover(
            mathlib=args.mathlib,
            core=args.core,
            model=model,
            baseline=args.fixed,
            max_attempts=args.attempts,
            deadline=None if warm else before + timeout,
        )
    except TimeoutError:
        show(
            dict(
                status="timeout",
                passed=False,
                attempts=0,
                code="",
                tactic="",
                label="",
                error="模型初始化时已达时限，计为失败。",
                axioms=[],
                ranking=[],
                trace=[],
                elapsed_ms=round(1000 * (time.perf_counter() - before), 3),
                warmup_ms=0,
                timeout_s=timeout,
            ),
            args.json,
        )
        return 1
    try:
        if warm:
            prover.start()
        setup = (time.perf_counter() - before) * 1000
        if args.command == "shell":
            print(
                f"Lean 已就绪，预热 {setup:.1f} ms。每行输入一条命题，输入 :q 退出。",
                file=sys.stderr,
                flush=True,
            )
            for line in sys.stdin:
                if line.strip() == ":q":
                    break
                if not line.strip():
                    continue
                result = prover.prove(line, timeout=timeout)
                show(dict(result, warmup_ms=setup), args.json)
                before = time.perf_counter()
                prover.start()
                setup = (time.perf_counter() - before) * 1000
            return 0
        remaining = timeout if warm else max(1e-12, timeout - setup / 1000)
        result = prover.prove(statement, timeout=remaining)
        if not warm:
            elapsed = (time.perf_counter() - before) * 1000
            result["elapsed_ms"] = round(elapsed, 3)
            if elapsed >= timeout * 1000:
                result.update(
                    status="timeout",
                    passed=False,
                    code="",
                    tactic="",
                    axioms=[],
                    label="",
                    error="已达单题时限，计为失败。",
                )
        result.update(warmup_ms=round(setup, 3) if warm else 0, timeout_s=timeout)
        if args.output and result["passed"]:
            dest = project_file(args.output)
            if dest.suffix != ".lean" or dest.is_relative_to(ROOT / "src"):
                raise ValueError("输出请使用项目内的 .lean 文件，避开 src。")
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(result["code"], encoding="utf-8")
        show(result, args.json)
        return 0 if result["passed"] else 1
    finally:
        prover.close()


def main():
    cli = argparse.ArgumentParser(description="本地 CPU 证明搜索与 Lean 4 核验")
    sub = cli.add_subparsers(dest="command", required=True)
    single = sub.add_parser("prove", help="证明单条命题。默认计入冷启动时间")
    source = single.add_mutually_exclusive_group()
    source.add_argument("statement", nargs="?", help="Lean 声明或命题表达式，亦可从 stdin 读取")
    source.add_argument("--file", help="项目内仅含单条命题的 UTF-8 文件")
    single.add_argument("--output", help="成功时保存完整 Lean 源码")
    single.add_argument("--warm", action="store_true", help="在单题计时前加载环境")
    shell = sub.add_parser("shell", help="常驻交互模式，每行一题")
    doctor = sub.add_parser("doctor", help="离线检测运行环境并证明示例")
    doctor.add_argument("--desktop", action="store_true", help="在隐藏窗口中验证首题生成与桌面控件")
    bench = None
    if not PORTABLE:
        bench = sub.add_parser("bench", help="评测 miniF2F 子集或独立新题")
        bench.add_argument("dataset", choices=DATASETS)
        bench.add_argument("--output", help="项目内的 JSON 报告文件名")
        bench.add_argument("--feedback", action="store_true", help="重建验证集训练反馈")
        sub.add_parser("build", help="用安装的 Lean 4.36.0 编译本地核验进程")
    for p in (single, shell, bench):
        if p is None:
            continue
        p.add_argument(
            "--timeout", type=float, help="秒，预热模式默认 2，单题冷启动默认 12，Mathlib 冷启动默认 90"
        )
        p.add_argument("--attempts", type=int, default=18, help="候选数上限，默认 18")
        p.add_argument("--fixed", action="store_true", help="固定顺序对照组，保留相同候选与检索器")
        mode = p.add_mutually_exclusive_group()
        mode.add_argument("--base", action="store_true", help="使用验证反馈调整前的权重")
        mode.add_argument("--int8", action="store_true", help="使用本地压缩的 INT8 排序器")
        if p != bench:
            imports = p.add_mutually_exclusive_group()
            imports.add_argument("--mathlib", action="store_true", help="启用本地 Mathlib 子集")
            imports.add_argument("--core", action="store_true", help="仅导入 Init，适用于基础整数运算")
            p.add_argument("--json", action="store_true", help="机器可读输出")
    args = cli.parse_args()
    if args.command == "doctor":
        from src.diagnostics import check

        return check(desktop=args.desktop)
    if args.command == "build":
        build()
        print(f"核验进程已编译  {VERSION}  {toolchain()}")
        return 0
    if args.timeout is not None and (not math.isfinite(args.timeout) or not 0 < args.timeout <= 3600):
        cli.error("时限须大于 0 且不超过 3600 秒")
    if not 1 <= args.attempts <= 128:
        cli.error("候选数须在 1 到 128 之间")
    model = MODEL.with_name("base.json") if args.base else COMPACT if args.int8 else MODEL
    if args.command != "bench":
        return run_prover(args, model)
    suffix = ("_fixed" if args.fixed else "") + ("_base" if args.base else "_int8" if args.int8 else "")
    out = project_file(args.output or f"outputs/{args.dataset}{suffix}.json")
    if out.suffix != ".json" or out.is_relative_to(ROOT / "models"):
        cli.error("请选择非模型目录下的 .json 输出文件")
    report = benchmark(
        args.dataset, model, args.timeout or 2.0, args.attempts, args.fixed, out, feedback=args.feedback
    )
    print(json.dumps(report["summary"], ensure_ascii=False, indent=2))
    print(f"{out}  ·  预热 {report['config']['startup_ms']:.1f} ms")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (RuntimeError, OSError, ValueError, TimeoutError) as exc:
        print(f"运行失败  {exc or 'Lean 预热超时'}", file=sys.stderr)
        raise SystemExit(2)
