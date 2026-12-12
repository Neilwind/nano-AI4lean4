"""Reproduce the previous CPU solver from the pinned source in reports/v2."""

import argparse
import hashlib
import json
from pathlib import Path
import sys
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parents[1]
ORIGINAL = HERE / "reports/v2/v1_source.zip"
SHA256 = "4078c3d264ffc2b70fd844e92161684fac3e096607c921fd0554def1b9473215"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "dataset", choices=("portable_test", "real_test", "fresh_portable", "fresh_real")
    )
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    target = (
        (HERE / args.output).resolve() if args.output else HERE / f"outputs/{args.dataset}_before.json"
    )
    if target.suffix != ".json" or not target.is_relative_to(HERE):
        parser.error("Use a project-local JSON output")
    if hashlib.sha256(ORIGINAL.read_bytes()).hexdigest() != SHA256:
        raise ValueError("Reference source checksum mismatch")
    ref = HERE / ".tmp/ref"
    with zipfile.ZipFile(ORIGINAL) as z:
        for name in z.namelist():
            path = ref / name
            data = z.read(name)
            if not path.exists() or path.read_bytes() != data:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
    sys.path.insert(0, str(ref))
    from src import runtime, engine, evaluation

    if (
        not runtime.NATIVE.exists()
        or runtime.WORKER.stat().st_mtime_ns > runtime.NATIVE.stat().st_mtime_ns
    ):
        runtime.build()
    engine.ROOT = evaluation.ROOT = HERE
    # The original bench recognized only the old real_* naming convention.
    real = args.dataset in ("real_test", "fresh_real")

    def factory(**kwargs):
        return engine.Prover(**dict(kwargs, mathlib=real))

    evaluation.Prover = factory
    result = evaluation.benchmark(
        args.dataset, HERE / "models/policy.json", 4 if real else 2, out=target, progress=False
    )
    print(args.dataset, json.dumps(result["summary"]), flush=True)


if __name__ == "__main__":
    main()
