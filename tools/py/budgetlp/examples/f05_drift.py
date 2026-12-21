"""Can a size-bound (linear) budget keep the F05 drift window away?  (brainstorm-30 items 5 and 8)

The F05 machines halt only if a block runs out while its drift d = b(i+1) - 5 b(i) is within about 10 of 0
(family README, "the two rare events"). A budget in the sense of this package is a linear inequality on the
block sizes. This script reads the recorded left-end block lists (data/f05_run.json) of the eight item-5
marker counters and the receding pair, and asks `trace.separate` for one inequality a.(x, y) + c >= 0 that
holds for every recorded adjacent pair (x, y) = (b(i), b(i+1)) and fails on the danger strip
|y - 5x| <= 10. It also prints the reason when there is none: two recorded pairs with drifts of opposite sign,
whose convex combination has drift exactly 0 (any convex invariant contains it).
usage: python3 -m budgetlp.examples.f05_drift   (from tools/py)
"""
import json
import os
from fractions import Fraction

from budgetlp.trace import separate

HOLD = os.path.join(os.path.dirname(__file__), "..", "..", "..", "..", "holdouts")
MACHINES = [
    "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---",
    "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---", "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---",
    "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---", "1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---",
    "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---", "1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---",
    "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---", "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---"]


def pairs(m, index=None):
    d = json.load(open(os.path.join(HOLD, m, "data", "f05_run.json")))
    out = []
    for e in d["left_end"]:
        b = [int(x) for x in e["blocks"]]
        rng = range(len(b) - 1) if index is None else ([index] if index < len(b) - 1 else [])
        for i in rng:
            out.append((b[i], b[i + 1]))
    return out


def witness(ps):
    """Two recorded pairs with opposite drift and the drift-0 point between them (exact)."""
    neg = [p for p in ps if p[1] - 5 * p[0] < 0]
    pos = [p for p in ps if p[1] - 5 * p[0] > 0]
    if not neg or not pos:
        return None
    p = min(neg, key=lambda q: q[0] + q[1])
    q = min(pos, key=lambda q: q[0] + q[1])
    dp, dq = p[1] - 5 * p[0], q[1] - 5 * q[0]
    t = Fraction(dq, dq - dp)  # t*p + (1-t)*q has drift 0
    pt = (t * p[0] + (1 - t) * q[0], t * p[1] + (1 - t) * q[1])
    assert pt[1] - 5 * pt[0] == 0
    return p, q, t, pt


if __name__ == "__main__":
    for m in MACHINES:
        for idx in (None, 0, 1):
            ps = pairs(m, idx)
            neg = sum(1 for x, y in ps if y < 5 * x)
            print("%s  pairs %s: %d recorded, %d with negative drift, %d positive" %
                  (m, "all" if idx is None else "(b%d,b%d)" % (idx + 1, idx + 2), len(ps), neg, len(ps) - neg))
            r = separate([{"x": x, "y": y} for x, y in ps], ["x", "y"],
                         bad_cons=["y - 5*x <= 10", "5*x - y <= 10", "x >= 0"], verbose=False)
            if r is not None:
                print("    budget:", r)
                continue
            w = witness(ps)
            if w:
                p, q, t, pt = w
                print("    no linear budget: %s (drift %d) and %s (drift %d) are both recorded; their mix with "
                      "weight %s has drift 0" % (p, p[1] - 5 * p[0], q, q[1] - 5 * q[0], t))
            else:
                print("    no linear budget (one drift sign only; the strip meets the hull elsewhere)")
