"""Sparse multiclass policy and a tiny nearest-neighbour index for library lemmas."""

from __future__ import annotations

from collections import Counter, defaultdict
import hashlib
import json
import math
from pathlib import Path
import re
import time
import zlib
from heapq import nsmallest

from .runtime import ROOT

LABELS = (
    "decide",
    "omega",
    "grind",
    "simp",
    "rfl",
    "ac_rfl",
    "rewrite",
    "apply",
    "witness",
    "induction",
    "split",
    "assumption",
    "ring",
    "linarith",
    "nlinarith",
    "norm_num",
    "positivity",
    "field_simp",
)
MODEL = ROOT / "models/policy.json"
COMPACT = ROOT / "models/policy.int8.gz"
INDEX = ROOT / "models/lemmas.idx"
SYMBOLS = r"≤≥≠<>∣∧∨→↔∀∃¬=+*/%^|-"
TOKENS = re.compile(r"[\w.']+|[" + re.escape(SYMBOLS) + "]")
NUMBERS = str.maketrans({"ℕ": "Nat", "ℤ": "Int", "ℚ": "Rat", "ℝ": "Real"})
DECL = re.compile(r"^(?:theorem|lemma)\s+\S+\s*")
PRIMITIVES = {
    "Nat",
    "Int",
    "Rat",
    "Real",
    "Fin",
    "Prop",
    "True",
    "False",
    "max",
    "min",
    "abs",
    "gcd",
    "lcm",
    "sqrt",
    "if",
    "then",
    "else",
    "Prime",
    "pow",
    "ModEq",
    "succ",
    "factorial",
    "log",
    "choose",
}


def rows(path: Path):
    with path.open(encoding="utf-8") as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def body(s):
    return DECL.sub("", s.strip()).translate(NUMBERS)


def decompose(s):
    """Separate hypotheses from the goal without splitting type ascriptions."""
    s = body(s)
    depth = 0
    for i, c in enumerate(s):
        if c in "({[⟨":
            depth += 1
        elif c in ")}]⟩":
            depth -= 1
        elif c == ":" and depth == 0:
            return s[:i].strip(), s[i + 1 :].strip()
    return "", s


def tokens(text):
    for tok in TOKENS.findall(text):
        last = tok.rsplit(".", 1)[-1]
        if tok in SYMBOLS:
            yield tok
        elif tok.isdecimal():
            yield tok if tok in ("0", "1", "2") else "#"
        elif last in PRIMITIVES:
            yield last
        elif "." in tok and len(last) > 1:
            yield "." + last
        else:
            yield "v"


def features(s):
    ctx, goal = decompose(s)
    x = {"bias": 1.0}
    for zone, text in (("H", ctx), ("G", goal)):
        seq = list(tokens(text))
        counts = Counter(seq)
        for tok, count in counts.items():
            x[zone + tok] = min(2.0, math.sqrt(count))
        for left, right in zip(seq, seq[1:]):
            x[zone + left + " " + right] = 0.55
        if seq:
            x[zone + ".first." + seq[0]] = 1.0
            x[zone + ".last." + seq[-1]] = 0.5
        if re.search(r"\b[a-z]\w*\s*\*\s*[a-z]\w*", text):
            x[zone + ".product"] = 1.6
    if not ctx and not any(t in ("v", "∀", "∃", "→") for t in tokens(goal)):
        x["closed"] = 3.0
    if re.search(r"\b\d{3,}\b", goal):
        x["big"] = 0.8
    if re.search(r"\^\s*\d", goal):
        x["power"] = 1.2
    if ctx and not re.search(r"[=<>≤≥∣≠]", ctx):
        x["no_hypothesis"] = 1.0
    return x


def fingerprint(s):
    """Typed token n-grams, ignoring theorem names and local variable spelling."""
    ctx, goal = decompose(s)
    seq = list(tokens(goal))
    f = Counter([":" + x for x in tokens(ctx) if x in ("Nat", "Int", "Rat")])
    for k in range(1, 4):
        f.update(" ".join(seq[i : i + k]) for i in range(len(seq) - k + 1))
    return f


class Policy:
    def __init__(self, path=MODEL, deadline=None):
        def check_time():
            if deadline is not None and time.perf_counter() >= deadline:
                raise TimeoutError

        check_time()
        if Path(path).suffix == ".gz":
            from .quantized import load_packed

            model = load_packed(path, cache_rows=128)
        else:
            model = json.loads(Path(path).read_text(encoding="utf-8"))
        check_time()
        if tuple(model["labels"]) != LABELS:
            raise ValueError("模型版本不匹配，请重新训练。")
        self.weights = model["weights"]
        self.meta = model["meta"]
        self.library = model["library"]
        self.index = None

    def index_key(self):
        library = json.dumps(self.library, ensure_ascii=False, separators=(",", ":")).encode()
        return hashlib.sha256(b"nano-tfidf-v1\0" + library).digest()

    def _prepare(self, deadline=None):
        if deadline is not None and time.perf_counter() >= deadline:
            raise TimeoutError
        try:
            raw = INDEX.read_bytes()
            if raw[:32] == self.index_key() and raw[32:64] == hashlib.sha256(raw[64:]).digest():
                decoder = zlib.decompressobj()
                data = decoder.decompress(raw[64:], 2**20)
                if decoder.eof:
                    index, idf, norms = json.loads(data)
                    if deadline is not None and time.perf_counter() >= deadline:
                        raise TimeoutError
                    self.index, self.idf, self.norms = index, idf, norms
                    return
        except TimeoutError:
            raise
        except (OSError, ValueError, zlib.error):
            pass
        self._build_index(deadline)

    def _build_index(self, deadline=None):
        # Build in local variables so a timeout cannot leave a partial index.
        index = defaultdict(list)
        for idx, (_, stmt) in enumerate(self.library):
            if deadline is not None and time.perf_counter() >= deadline:
                raise TimeoutError
            for token, count in fingerprint(stmt).items():
                index[token].append((idx, count))
        self.idf = {t: math.log((1 + len(self.library)) / (1 + len(v))) + 0.1 for t, v in index.items()}
        norms = [0.0] * len(self.library)
        for key, pairs in index.items():
            if deadline is not None and time.perf_counter() >= deadline:
                raise TimeoutError
            for idx, tf in pairs:
                norms[idx] += (self.idf[key] * tf) ** 2
        self.norms = [math.sqrt(n) or 1 for n in norms]
        self.index = index

    def rank(self, s):
        scores = [0.0] * len(LABELS)
        for key, value in features(s).items():
            for i, weight in enumerate(self.weights.get(key, ())):
                scores[i] += weight * value
        return sorted(zip(LABELS, scores), key=lambda p: -p[1])

    def retrieve(self, s, limit=4, deadline=None):
        if self.index is None:
            self._prepare(deadline)
        scores = defaultdict(float)
        for token, tf in fingerprint(s).items():
            if token in self.index:
                w = self.idf[token] ** 2 * tf
                for i, count in self.index[token]:
                    scores[i] += w * count
        order = nsmallest(limit, scores, key=lambda i: -scores[i] / self.norms[i])
        matches = [self.library[i][0] for i in order]
        # The Nat and Int libraries share many lemma suffixes. Try the matching
        # namespace first when the declaration explicitly uses one of the two.
        # Missing names simply fail in Lean, just like other retrieved premises.
        if ("Nat.gcd" in s or "Nat.lcm" in s) and "Int" not in s:
            matches = [re.sub(r"^Int\.(gcd|lcm)", r"Nat.\1", n) for n in matches]
        return list(dict.fromkeys(matches))
