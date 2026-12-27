"""Can a base rule of lean/Macro.lean pass one of the events of lean/StepPairs.lean?

usage: python3 -B holdouts/MACHINE/py/rulecheck.py

Replays every rule of `macro_rules.py` cell by cell for all counts 0 to 6 and prints the cells from the head on each
time state C reads a 0.  `calm`: they start 000 or 0110; `event`: they do not; `open`: the cells the rule fixes do not
decide it.  A computation for small counts, not a proof for all of them.
"""
import itertools
import os
import re
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from macro_rules import RULES  # noqa: E402
from macroeng import TR  # noqa: E402

COUNTS = range(7)


def expand(tokens, env):
    """The cells of a list of tokens such as `(10)^2n+1`."""
    out = ""
    for t in tokens:
        m = re.match(r"\((\d+)\)\^(.*)", t)
        out += m[1] * eval(re.sub(r"(\d)([a-z])", r"\1*\2", m[2]), {}, env) if m else t
    return out


def split(cfg):
    """`L left STATE> right R` as (left tokens, state, right tokens)."""
    toks = cfg.split()[1:-1]
    h = next(i for i, t in enumerate(toks) if t.endswith(">"))
    return toks[:h], toks[h][0], toks[h + 1:]


def kind(cells):
    good = ("000", "0110")
    if cells.startswith(good):
        return "calm"
    return "open" if any(g.startswith(cells) for g in good) else "event"


def main():
    seen = defaultdict(set)
    for name, a, b, _ in RULES:
        (l, q0, r), (l2, q2, r2) = split(a), split(b)
        names = sorted(set(re.findall(r"[a-z]", " ".join(t[t.index("^"):] for t in l + r if "^" in t))))
        for vals in itertools.product(COUNTS, repeat=len(names)):
            env = dict(zip(names, vals))
            left = expand(l, env)
            tape, p, q = list(left + expand(r, env)), len(left), q0
            end = (expand(l2 + r2, env), len(expand(l2, env)), q2)
            n = 0
            while n == 0 or ("".join(tape), p, q) != end:
                if q == "C" and tape[p] == "0":
                    seen[name, kind("".join(tape[p:p + 4]))].add("".join(tape[p:p + 4]))
                w, d, q = TR[q, int(tape[p])]
                tape[p] = str(w)
                p += d
                n += 1
    for (name, k), cells in sorted(seen.items()):
        print(f"{name:12} {k:6} {' '.join(sorted(cells))}")
    print(f"{len(RULES)} rules, {sum(k != 'calm' for _, k in seen)} with an event or an open case")


if __name__ == "__main__":
    main()
