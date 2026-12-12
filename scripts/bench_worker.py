"""Recheck the same validation traces for different Lean workers, without invoking the policy."""

from __future__ import annotations
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
from queue import Empty, Queue
from statistics import median
import subprocess
import sys
from textwrap import indent
import threading
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.runtime import EXE, NATIVE, ROOT, local_env, toolchain


def workload(dataset):
    report = ROOT / f"reports/{dataset}_valid_base.json"
    source = ROOT / f"data/benchmarks/{dataset}_valid.jsonl"
    rows = [json.loads(line) for line in source.read_text(encoding="utf-8").splitlines()]
    cases = json.loads(report.read_text(encoding="utf-8"))["records"]
    for row, case in zip(rows, cases, strict=True):
        if row["id"] != case["id"]:
            raise ValueError("Validation ID mismatch")
        text = " ".join(row["statement"].split())
        for trace in case["trace"]:
            code = text + " := by\n" + indent(trace["tactic"], "  ") + "\n"
            yield case["id"], code, trace["ok"], case["axioms"] if trace["ok"] else None


def safety():
    for code, expected in [
        ("theorem probe : True := by trivial", True),
        ("theorem probe : False := by sorry", False),
        ("theorem probe : False := by admit", False),
        ("theorem probe : False := by decide", False),
        ("theorem probe : False := by exact True.intro", False),
        ("theorem probe : True := by trivial\ntheorem probe2 : True := by trivial", False),
        ("theorem probe : True := by exact ?", False),
        ("theorem probe : 2 = 2 := by native_decide", False),
        ("theorem probe : 2 = 2 := by exact True.intro", False),
        ("theorem probe : 2 = 2 := by rfl", True),
        ("theorem probe : 2 = 3 := by rfl", False),
        ("theorem probe : 2 = 3 := by sorry", False),
        ("theorem probe : 2 = 3 := by decide", False),
        ("axiom probe : False", False),
        ("theorem wrong : True := by trivial", False),
        ("theorem probe : True := by trivial", True),
    ]:
        yield "probe", code, expected, [] if expected else None
    yield "cross", "theorem cross : True := by exact probe", False, None


@contextmanager
def session(exe, dataset, core=False):
    cfg = (
        json.loads((ROOT / "vendor/mathlib.json").read_text(encoding="utf-8"))
        if dataset == "real"
        else {"modules": [] if core else ["Std"], "paths": []}
    )
    env = local_env(toolchain(), [ROOT / p for p in cfg["paths"]])
    start = time.perf_counter()
    proc = subprocess.Popen(
        [exe, "Init", *cfg["modules"]],
        cwd=ROOT,
        env=env,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    output = Queue()

    def read():
        for line in proc.stdout:
            output.put(line.decode("utf-8", errors="replace").strip())
        output.put(None)

    def run(name, code):
        request = json.dumps({"name": name, "code": code}, ensure_ascii=False)
        proc.stdin.write((request + "\n").encode("utf-8"))
        proc.stdin.flush()
        line = output.get(timeout=15)
        if line is None:
            raise RuntimeError("Worker exited during check")
        try:
            return json.loads(line)
        except json.JSONDecodeError:
            raise RuntimeError(f"Worker returned {line!r} for {code}") from None

    reader = threading.Thread(target=read, daemon=True)
    reader.start()
    try:
        status = output.get(timeout=120)
        if status != "READY":
            raise RuntimeError(f"Worker startup failed: {status}")
        yield (time.perf_counter() - start) * 1000, run
    except Empty as e:
        raise TimeoutError("Worker did not reply in time") from e
    finally:
        proc.kill()
        proc.wait()
        proc.stdin.close()
        reader.join()
        proc.stdout.close()


def compare(exe, dataset, core=False):
    samples = list(workload(dataset))
    with session(exe, dataset, core=core) as (startup, run):
        timings = []
        for batch in (samples, list(safety())):
            for name, code, expected, ax in batch:
                start = time.perf_counter()
                answer = run(name, code)
                if batch is samples:
                    timings.append((time.perf_counter() - start) * 1000)
                if answer["ok"] != expected or (expected and set(answer["axioms"]) != set(ax)):
                    raise ValueError(f"Unexpected result {answer} for {code}")
    return dict(
        dataset=dataset,
        core=core,
        worker=str(exe.relative_to(ROOT)),
        checks=len(samples),
        startup_ms=round(startup, 2),
        total_ms=round(sum(timings), 2),
        median_ms=round(median(timings), 2),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dataset", choices=("portable", "real"), default="portable")
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--worker", action="append")
    parser.add_argument("--core", action="store_true", help="Use only Init for the Std validation trace")
    args = parser.parse_args()
    if args.core and args.dataset == "real":
        parser.error("Init alone cannot run the Mathlib validation workload")
    exes = [NATIVE] if not args.worker else [(ROOT / p).resolve() for p in args.worker]
    for index in range(args.rounds):
        for exe in exes[:: 1 if index % 2 == 0 else -1]:
            if not exe.is_relative_to(ROOT) or exe.suffix != EXE:
                parser.error("Use worker binaries inside the project only")
            print(json.dumps(compare(exe, args.dataset, args.core)), flush=True)
