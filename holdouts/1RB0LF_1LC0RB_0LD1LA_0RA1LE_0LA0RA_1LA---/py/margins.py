#!/usr/bin/env python3
"""How close can a run length of 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA--- come to zero?

At a visit (A on the leftmost 1) the tape is a list of runs (01)^x with a separator before each: `1` or `001`.
Two `1` separators with nothing between them (the word 11 inside `1 (01)^x 1 1 (01)^c 1 (01)^m`) are written Z.
A run x before a Z loses one copy per visit while the runs after the Z are used up; if it reached 0 the word 1111
would appear, which is what a halt needs (c/pass_check.cpp).  The script plays rounds from round starts, adds 0 to 3
to every long run before each round (so the parities, which choose the branch, are free) and keeps the tapes that
are worst so far.  It reports

  margin   min over rounds of  (x when the Z after it is gone) / (x when the Z appeared), long runs only
  tail/n   max over round starts of  (total length of the tail runs) / (main count n)
  right/n  the same without the first tail run

usage: margins.py [SECONDS=120] [SEED=1]
"""
import os
import random
import re
import sys
import time

_a = sys.argv[1:]
sys.argv = [sys.argv[0], "0"]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_rounds as fr  # noqa: E402
from fast_rounds import Config, itersym, symtm  # noqa: E402

LONG = 200


def runs(s, cap=None):
    """token string of a tape that starts with 1 -> [0, sep, run, sep, run, ...], sep = 's' + number of 0s before the 1
    ((011)^k is written out, at most `cap` copies)"""
    out, g = [0], 0
    for t in s.split():
        m = re.match(r"\((\d+)\)\^(\d+)$", t)
        if m and m.group(1) == "01":
            k = int(m.group(2))
            if k and g == 0:
                out[-1] += k
            elif k:
                out += [f"s{g + 1}", k - 1]
                g = 0
            continue
        cells = m.group(1) * (min(int(m.group(2)), cap) if cap else int(m.group(2))) if m else t
        for c in cells:
            if c == "0":
                g += 1
            else:
                if g == 1:
                    out[-1] += 1
                else:
                    out += [f"s{g}", 0]
                g = 0
    return out


def tokens(l):
    return " ".join(" ".join("0" * int(x[1:]) + "1") if isinstance(x, str) else f"(01)^{x}" for x in l if x != 0)


def chain(l):
    """positions of the runs that are being used up: n, then every m in `... Z c 1 m`"""
    i, out = 4, [4]
    while i + 6 < len(l) and l[i + 1:i + 4] == ["s0", 0, "s0"] and l[i + 5] == "s0":
        i += 6
        out.append(i)
    return out


def one_round(l):
    """(next round start, margin of this round) from the round start l; the round start is 'HALT' on a halt"""
    c = Config.parse("0^inf A> " + tokens(l) + " 0^inf")
    hist, start, margin = [], {}, 1.0
    prev = [l[i] for i in chain(l)]
    for i in range(len(prev) - 1):
        start[i] = prev[i]
    try:
        while True:
            first = [True]

            def stop(x):
                if first[0]:
                    first[0] = False
                    return False
                return fr.at_left(x)
            fr.run2(c, stop)
            c = itersym.nf(c)
            s = fr.show(c)
            e = runs(s, 6)
            if len(e) >= 5 and e[1] == "s0" and e[3] == "s0":
                ms = [e[i] for i in chain(e)]
                for i in range(max(len(ms), len(prev))):
                    had, has = i < len(prev) - 1, i < len(ms) - 1
                    if has and not had:
                        start[i] = ms[i]
                    if had and not has and i < len(ms) and start.get(i, 0) > LONG:
                        margin = min(margin, (ms[i] + 2) / start.pop(i))
                prev = ms
                if e[2] == 4:
                    return runs(s), margin
            sig, es = itersym.shape(c), [x.k for x in itersym.exps(c)]
            hist = (hist + [(sig, es)])[-5:]
            if len(hist) == 5 and all(h[0] == sig for h in hist):
                d = [[b - a for a, b in zip(hist[i][1], hist[i + 1][1])] for i in range(4)]
                ks = [(x - fr.MARGIN) // -y for x, y in zip(es, d[0]) if y < 0]
                if d[0] == d[1] == d[2] == d[3] and ks and min(ks) >= 2:
                    c = itersym.with_exps(c, [x + min(ks) * y for x, y in zip(es, d[0])])
                    hist = []
            c.steps = symtm.lin(0)
    except symtm.Halted:
        return "HALT", margin


def tail(l, skip=0):
    v = [x for x in l[5:] if not isinstance(x, str) and x > 3]
    return sum(v[skip:]) / l[4]


def shrink(l):
    """scale the long runs down, so that the numbers stay small"""
    if l[4] < 10**22:
        return l
    f = l[4] // 10**14
    return [x if isinstance(x, str) or x < 1000 else x // f + 7 for x in l]


def main(seconds, seed):
    rng, t0, n = random.Random(seed), time.time(), 0
    worst, most, most1 = 1.0, 0.0, 0.0
    pop = [[0, "s0", 4, "s0", 10**9 + rng.randint(0, 99), "s2", 12] for _ in range(24)]
    while time.time() - t0 < seconds:
        new = []
        for l in pop:
            for _ in range(4):
                q = [x + rng.randint(0, 3) if i >= 4 and not isinstance(x, str) and x > LONG else x
                     for i, x in enumerate(l)]
                r, m = one_round(q)
                n += 1
                if r == "HALT":
                    print("HALT from", tokens(q))
                    return
                worst, most, most1 = min(worst, m), max(most, tail(r)), max(most1, tail(r, 1))
                new.append((m, shrink(r)))
        ls = [r for _, r in new]
        pop = (sorted(ls, key=tail, reverse=True)[:8] + sorted(ls, key=lambda l: -tail(l, 1))[:8]
               + [r for _, r in sorted(new, key=lambda x: x[0])[:4]] + rng.sample(ls, 4))
    print(f"{n} rounds, no halt; margin {worst:.6f}, tail/n {most:.6f}, right/n {most1:.6f}")


if __name__ == "__main__":
    main(float(_a[0]) if _a else 120, int(_a[1]) if len(_a) > 1 else 1)
