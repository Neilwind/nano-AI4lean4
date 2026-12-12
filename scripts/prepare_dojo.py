"""Extract arithmetic first steps from the *training* partition without loading 442 MB JSON."""
from pathlib import Path
import hashlib
import io
import json
import tarfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / ".tmp/dojo.tar.gz"
DEST = ROOT / "data/train"
PATHS = ("Mathlib/Data/Nat/", "Mathlib/Data/Int/", "Mathlib/Data/Rat/",
         "Mathlib/NumberTheory/", "Mathlib/Algebra/Order/Ring/",
         "Mathlib/Algebra/Group/Nat", "Mathlib/Algebra/Group/Int")


def entries(stream):
    decoder = json.JSONDecoder()
    text = ""
    while chunk := stream.read(1024 * 1024):
        text += chunk
        pos = 0
        while True:
            while pos < len(text) and text[pos] in "[ ,\r\n\t":
                pos += 1
            try:
                entry, pos = decoder.raw_decode(text, pos)
            except json.JSONDecodeError:
                text = text[pos:]
                break
            yield entry
    if text.strip() != "]":
        raise ValueError("Truncated JSON array")


def main():
    with ARCHIVE.open("rb") as stream:
        if hashlib.file_digest(stream, "md5").hexdigest() != "1c7c4727e6d94ba79994408efe5f73dd":
            raise ValueError("Expected Zenodo record 15382959")
    with tarfile.open(ARCHIVE) as tf:
        base = "leandojo_benchmark_4/"
        (DEST / "LICENSE.mathlib4").write_bytes(tf.extractfile(base + "licenses/mathlib4").read())
        stream = tf.extractfile(base + "novel_premises/train.json")
        count = 0
        with (DEST / "dojo_train.jsonl").open("w", encoding="utf-8", newline="\n") as f:
            for item in entries(io.TextIOWrapper(stream, encoding="utf-8")):
                if not item["file_path"].startswith(PATHS) or not item["traced_tactics"]:
                    continue
                first = item["traced_tactics"][0]
                state = first["state_before"]
                if len(state) > 750 or state.count("⊢") != 1:
                    continue
                ctx, goal = state.split("⊢")
                # This is a feature string, not necessarily a standalone theorem.
                text = " ".join(f"({line})" for line in ctx.splitlines() if line.strip())
                row = {"id": item["full_name"], "source": item["file_path"],
                       "state": text + " : " + goal.strip(), "first": first["tactic"]}
                print(json.dumps(row, ensure_ascii=False), file=f)
                count += 1
        print(count, "training states")


if __name__ == "__main__":
    main()
