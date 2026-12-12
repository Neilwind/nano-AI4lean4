"""Regenerate successful certificates from local benchmark reports and check with lean directly."""

from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from textwrap import indent

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.engine import Prover, parse_statement
from src.evaluation import DATASETS, summary, uses_mathlib
from src.scheduling import PROFILE
from src.policy import MODEL, rows
from src.runtime import ROOT, VERSION, local_env, toolchain


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def audit(name):
    report = json.loads((ROOT / f"reports/{name}.json").read_text(encoding="utf-8"))
    config, results = report["config"], report["records"]
    require(config["lean"] == VERSION, "Toolchain mismatch")
    dataset = config["dataset"]
    require(dataset in DATASETS, "Unknown dataset")
    require(config["model"] in ("policy.json", "base.json", "policy.int8.gz"), "Unknown model")
    version = config.get("search", "legacy")
    require(version in {"legacy", "v2", "v3", "v4", "v5"}, "Unknown search version")
    edition = 1 if version == "legacy" else int(version[1:])
    if edition >= 2:
        require(
            hashlib.sha256(PROFILE.read_bytes()).hexdigest() == config["schedule_sha256"],
            "Cost profile mismatch",
        )
    path = ROOT / "data/benchmarks" / (dataset + ".jsonl")
    model = MODEL.with_name(config["model"])
    for src, field in ((path, "dataset_sha256"), (model, "model_sha256")):
        require(hashlib.sha256(src.read_bytes()).hexdigest() == config[field], f"Changed {src.name}")
    require(report["summary"] == summary(results), "Inconsistent metrics")
    prover = Prover(
        mathlib=uses_mathlib(dataset),
        model=model,
        baseline=config["order"] == "fixed",
        legacy=edition == 1,
        edition=edition,
    )
    source = [prover.header]
    expected = {}
    for row, r in zip(rows(path), results, strict=True):
        ident, s = parse_statement(row["statement"], prover.mathlib)
        require(row["id"] == r["id"] == ident, "Changed theorem ID")
        plans = list(prover.plan(s))
        trace = [(t["label"], t["tactic"]) for t in r["trace"]]
        require(plans[: len(trace)] == trace, f"Search changed for {ident}")
        require(r["attempts"] <= config["max_attempts"], ident)
        require(r["passed"] == (r["status"] == "proved"), ident)
        if not r["passed"]:
            require(not r["code"], f"Failed theorem exported {ident}")
            continue
        require(r["elapsed_ms"] <= 1000 * config["timeout_s"], f"Late result {ident}")
        require(r["trace"][-1]["ok"] and trace[-1] == (r["label"], r["tactic"]), ident)
        command = s + " := by\n" + indent(r["tactic"], "  ") + "\n"
        require(r["code"] == prover.header + command, f"Statement or proof changed for {ident}")
        source.extend([command, f"#print axioms {ident}\n\n"])
        expected[ident] = set(r["axioms"])
    dest = ROOT / "reports" / (name + ".lean")
    dest.write_text("".join(source), encoding="utf-8")
    lean = toolchain()
    run = subprocess.run(
        [lean, "-j2", dest],
        cwd=ROOT,
        env=local_env(lean, prover.checker.paths),
        capture_output=True,
        timeout=240,
    )
    text = (run.stdout + run.stderr).decode("utf-8", errors="replace")
    if run.returncode:
        raise RuntimeError(text[:3000])
    actual = {}
    for match in re.finditer(
        r"'(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])", text
    ):
        deps = set(match[2].split(", ")) if match[2] else set()
        require(deps <= {"propext", "Classical.choice", "Quot.sound"}, match[0])
        actual[match[1]] = deps
    require(actual == expected, "Mismatch in axiom audits " + text[:700])
    print(f"{name}  {len(actual)} proofs replayed and audited", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "names",
        nargs="*",
        default=["v5/" + x for x in DATASETS if not x.endswith("_valid")],
    )
    for arg in parser.parse_args().names:
        if not re.fullmatch(
            r"(?:v[2345]/)?(?:(?:portable|real)_(?:test|valid)|fresh_(?:portable|real)|challenge_(?:std|real)|extended_real|remainder_real)(?:_base|_fixed|_before|_int8)?",
            arg,
        ):
            parser.error("Use only local report names without extensions")
        audit(arg)
