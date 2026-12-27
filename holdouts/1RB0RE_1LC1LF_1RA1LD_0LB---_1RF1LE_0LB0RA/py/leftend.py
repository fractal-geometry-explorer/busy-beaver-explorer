"""The left end of the base-4 wall counter, followed for 10^25 overflows and more, for both starts of the table.

Same idea as the forecast of 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA (`py/forecast.py`): a digit sees the digits below it only through carries, so
the leftmost digits are followed alone, with filler digits below them; whole overflow cycles are done at once while
every run moves by a constant.  Two differences:

  * The filler never dies.  forecast.py keeps the last digits born in the reduced run as its lower part; after the first
    merge one of them moves up among the real digits and dies too early.  Here the lower part is made new after every
    cycle, from zero digits with huge runs.
  * How far the result is exact.  When a digit x runs out, either x disappears, or its neighbours y and z become one
    digit with the sum of their runs (each up to a small constant).  So a digit does not lose from what happens below
    it, and the last kept digit lives at least as long as its run says.  Everything left of it is exact as long as it lives.  When it is the next to run out, it is
    dropped and its left neighbour becomes the last digit.

An overflow is a carry that passes all digits; digit i from the left loses 4^(i-1) words at each.

usage: python3 leftend.py check own|twin         the reduced run against later tapes of the exact run (about 3 min)
       python3 leftend.py own|twin SWEEPS [G]    own: this machine; twin: 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---
                                                 exact run to 10^SWEEPS sweeps, then its first G digits (default 40)
"""
import os
import sys

import hunt
from hunt import E, MT, OLD, S, Run

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA", "py"))
import forecast as F  # noqa: E402
C = F.C


def setup(twin):
    """load the macro engine with the table of this machine or of the twin"""
    C.MEMO.clear()
    C.load(F.CONFIGS[F.M2][0], "twin")
    spec = OLD if twin else S
    spec.shapes.update(C.SPEC.shapes)
    spec.order = sorted(spec.shapes.items(), key=lambda kv: -len(kv[1]))
    C.SPEC = C.M.SPEC = C.M.DG.SPEC = E.S = spec


def exact(twin, marks, zero):
    """the first states of the exact run after the given numbers of sweeps (zero: with zero walls on the first 60 digits)"""
    a = None
    for _, cells in hunt.nd.twin.direct_samples(C.SPEC, 1e6):
        b = C.SPEC.parse_cells(cells)
        if b and all(w in MT.STD for w, _ in b[1]):
            a = b
    run = Run(E, a[1], a[2], a[3], 0, 0, jumps=False)
    for n in marks:
        while run.sw < n or zero and any(w != "S0" for w, _ in run.D[1:60]):
            assert not run.step(), "halt"
        yield a[0], list(run.D), run.L, a[3]


def life(d, i):
    return d[i][1] // 4 ** (i - 1)


def cycle(top, ctx, end, big):
    """one overflow of the kept digits `top` over fresh filler; the kept digits after it"""
    filler = [("S0", big + 2 * i) for i in range(3)]
    st = F.next_overflow((ctx, top + filler, big, end), 900)
    assert st[0] not in ("STOP", "TIMEOUT"), st
    d = st[1]
    return d[:next(i for i, (_, r) in enumerate(d) if r > big // 2)]


def start(st, g):
    ctx, d, _, end = st
    big = 10 ** (len(str(4 ** g)) + 40)
    F.REF[0] = None
    first = F.next_overflow((ctx, d[:g + 1] + [("S0", big + 2 * i) for i in range(3)], big, end), 900)
    F.REF[0] = first[1][0][0]
    return first[1][:next(i for i, (_, r) in enumerate(first[1]) if r > big // 2)], (ctx, end, big)


def follow(st, g, limit=float("inf"), each=None):
    """the merges at the left end: (overflow, index of x, K(y, x), Delta(x, z), number of exact digits), and the digits left.
    With `each`, every overflow is done singly and each(n, top) is called after it."""
    top, rest = start(st, g)
    n, merges = 1, []
    while len(top) > 4 and n < limit:
        if each:
            each(n, top)
        lives = [(life(top, i), i) for i in range(1, len(top))]
        if min(lives)[1] == len(top) - 1 and min(lives)[0] < 8:
            top = top[:-1]          # the last digit is next: from here on its left neighbour is the last one
            continue
        new = cycle(top, *rest)
        if len(new) == len(top):
            n += 1
            moved = [b[1] - a[1] for a, b in zip(top, new)]
            if not each and cycle(new, *rest) == [(w, r + m) for (w, r), m in zip(new, moved)]:
                k = min(r // -m for (_, r), m in zip(new, moved) if m < 0) - 4
                if k > 0:
                    new = [(w, r + k * m) for (w, r), m in zip(new, moved)]
                    n += k
        else:
            assert len(new) in (len(top) - 1, len(top) - 2), (n, len(top), len(new))
            x = min(lives)[1]
            # it can take a few overflows until every wall is the zero wall again
            n += top[1][1] - new[1][1] if x > 2 else 4
            row = next(q for q in MT.drift_rows(top) if q[0] == x)
            merges.append((n, x, row[4], row[5], len(top) - 2))
        top = new
    return merges, n, top


def check(twin):
    """From a tape with few digits, so that there are merges on the way, to later tapes of the exact run"""
    setup(twin)
    marks = [20, 200, 300]
    base, *later = exact(twin, [10 ** e for e in marks], False)
    want = {e: st[1] for e, st in zip(marks[1:], later) if all(w == "S0" for w, _ in st[1][1:20])}
    print("tapes with zero walls at the left end, after 10^n sweeps, n =", list(want), flush=True)

    def each(n, top):
        for e, d in want.items():
            if [tuple(q) for q in d[:len(top) - 1]] == [tuple(q) for q in top[:-1]]:
                print(f"after {n} overflows: the {len(top) - 1} exact digits are those of the run after 10^{e} sweeps", flush=True)
    merges, n, _ = follow(base, len(base[1]) - 1, 1700, each)
    print(f"{len(merges)} merges in {n} overflows")


def main():
    sys.setrecursionlimit(100000)
    if sys.argv[1] == "check":
        return check(sys.argv[2] == "twin")
    twin = sys.argv[1] == "twin"
    setup(twin)
    st = next(exact(twin, [10 ** int(sys.argv[2])], True))
    g = min(int(sys.argv[3]) if len(sys.argv) > 3 else 40, len(st[1]) - 1)
    merges, n, top = follow(st, g)
    print(f"{len(st[1])} digits, the first {g} kept: no halt in {n:.4g} overflows, {len(merges)} merges")
    danger = sorted((q for q in merges if q[2] == 1 and q[3] > 0), key=lambda q: q[3])
    print(f"{len(danger)} of them with K = 1 and Delta > 0; sum of 12/Delta = {sum(12 / q[3] for q in danger):.2g}; the smallest Delta:")
    for q in danger[:5]:
        print(f"  Delta = {q[3]:.4g} at overflow {q[0]:.4g}, digit {q[1]} from the left")
    print("exact digits left after some of the merges:", ", ".join(f"{q[4]} at {q[0]:.2g}" for q in merges[::5] + merges[-1:]))
    print("the last merges:", *[f"  overflow {q[0]:.4g}: digit {q[1]}, K = {q[2]}, Delta = {q[3]:.4g}" for q in merges[-5:]], sep="\n")


if __name__ == "__main__":
    main()
