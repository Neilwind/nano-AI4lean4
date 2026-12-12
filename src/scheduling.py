"""Budget-aware ordering for tactics measured locally on training and validation data."""

from __future__ import annotations

import json
import math
import re
from .policy import decompose, ROOT

PROFILE = ROOT / "models/costs.json"


def family(s, real):
    ctx, goal = decompose(s)
    s = ctx + " " + goal
    if not ctx and not re.search(r"[∀∃→]", goal):
        if re.search(r"\^\s*[0-9]{3,}", goal):
            return "large-power"
        return "closed-eq" if "=" in goal else "closed"
    if any(c in goal for c in ("∃", "∣", "↔")):
        return "construct"
    if "gcd" in s or "lcm" in s:
        return "gcd"
    if real:
        if "sqrt" in goal:
            return "sqrt"
        if re.search(r"/\s*(?:\(|[^\W\d_])", s):
            return "quotient"
        if "^" in s or re.search(r"\b[a-z]\w*\s*\*\s*[a-z]", s):
            return "bound" if any(c in goal for c in "<>≤≥") else "poly"
        return "linear"
    if "%" in s:
        return "residue"
    if "^" in s or re.search(r"\b[a-z]\w*\s*\*\s*[a-z]", s):
        return "poly"
    return "linear"


class Schedule:
    def __init__(self, real, path=PROFILE):
        self.real = real
        self.profiles = (
            json.loads(path.read_text(encoding="utf-8"))["real" if real else "portable"]
            if path.is_file()
            else {}
        )

    def proposals(self, s, ranked):
        key = family(s, self.real)
        profile = self.profiles.get(key, {})
        if not profile or key in ("gcd", "construct"):
            return []
        # Expected successes per millisecond with a tempered logit prior.
        scores = dict(ranked)
        best = max(scores.values())
        entries = []
        for name, (wins, count, mean_ms) in profile.items():
            if not wins or wins * 2 < count:
                continue
            prior = math.exp(max(-0.65, (scores[name] - best) * 0.035))
            entries.append((prior * wins / count / max(mean_ms, 1), name))
        entries.sort(reverse=True)
        return [name for _, name in entries[:2]]
