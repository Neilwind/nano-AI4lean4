"""Run the frozen second edition, using identical local weights, scheduler and Lean binary."""

from pathlib import Path
from hashlib import sha256
import sys
import zipfile
import json
import argparse

HERE = Path(__file__).resolve().parents[1]
SNAPSHOT = HERE / "reports/v3/v2_source.zip"
EXPECTED = "b4ab8877987a6702f99a636a114f0f95a3e992ac2440c67f1f79ae6318b06223"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "dataset",
        choices=(
            "portable_valid",
            "portable_test",
            "real_test",
            "real_valid",
            "fresh_portable",
            "fresh_real",
            "challenge_std",
            "challenge_real",
            "extended_real",
            "remainder_real",
        ),
    )
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    target = (
        (HERE / args.output).resolve() if args.output else HERE / f"outputs/{args.dataset}_before.json"
    )
    if target.suffix != ".json" or not target.is_relative_to(HERE):
        parser.error("Use a local report path")
    if sha256(SNAPSHOT.read_bytes()).hexdigest() != EXPECTED:
        raise ValueError("Source snapshot changed")
    ref = HERE / ".tmp/v2_ref"
    with zipfile.ZipFile(SNAPSHOT) as z:
        if z.read("src/Worker.lean") != (HERE / "src/Worker.lean").read_bytes():
            raise ValueError("Shared Lean worker changed")
        for name in z.namelist():
            path = ref / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(z.read(name))
    (ref / "models").mkdir(exist_ok=True)
    (ref / "models/costs.json").write_bytes((HERE / "models/costs.json").read_bytes())
    sys.path.insert(0, str(ref))
    from src import engine, evaluation, runtime

    runtime.ROOT = engine.ROOT = evaluation.ROOT = HERE
    runtime.TMP = HERE / ".tmp"
    runtime.WORKER = HERE / "src/Worker.lean"
    runtime.NATIVE = HERE / "build" / runtime.NATIVE.name
    evaluation.DATASETS = (
        *evaluation.DATASETS,
        "challenge_std",
        "challenge_real",
        "extended_real",
        "remainder_real",
    )
    # Teach the archived benchmarking code the names and domains of the new sets.
    old = evaluation.uses_mathlib
    evaluation.uses_mathlib = lambda name: name in (
        "challenge_real",
        "extended_real",
        "remainder_real",
    ) or old(name)
    seconds = 4 if evaluation.uses_mathlib(args.dataset) else 2
    report = evaluation.benchmark(
        args.dataset, HERE / "models/policy.json", seconds, out=target, progress=False
    )
    print(args.dataset, json.dumps(report["summary"]), flush=True)


if __name__ == "__main__":
    main()
