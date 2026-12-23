"""Census of the cell steps the macro engine still takes (prototype py/macroeng.py), to see how it could stop.

usage: python3 holdouts/MACHINE/py/rawcensus.py N [STATE]     N prototype moves from blank tape in STATE (default A)

The engine stops only on a cell step, and the table halts only when C reads 0 with 1 then 0 next (then D reads the 1
and F reads the 0).  This prints, for the cell steps of the run: the (state, three cells from the head) windows with
counts; where B and C read a 0; and the cells the run rules hand to state B (on a 0) and to state C.
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from macroeng import F, pop  # noqa: E402


def cells(xs, k):
    out = []
    xs = list(xs)
    while len(out) < k:
        b, xs = pop(xs)
        out.append(b)
    return "".join(map(str, out))


def blank(xs):
    return all(it[0] == "b" and not any(it[1]) for it in xs)


def main():
    n_moves = int(float(sys.argv[1]))
    start = sys.argv[2] if len(sys.argv) > 2 else "A"
    n = ([], [], start)
    win = collections.Counter()
    zero = collections.Counter()
    handed = collections.Counter()
    for i in range(n_moves):
        lt, rt, q = n
        n2, is_rule = F(n)
        if n2 is None:
            print("STOP at move", i)
            break
        if not is_rule:
            w = cells(rt, 3)
            win[(q, w)] += 1
            if q in "BC" and w[0] == "0":
                zero[(q, "blank from the head on" if blank(rt) else "inside the tape: " + w)] += 1
        elif n2[2] == "C" or (n2[2] == "B" and cells(n2[1], 1) == "0"):
            handed[(n2[2], "blank" if blank(n2[1]) else cells(n2[1], 3))] += 1
        n = n2
    print("start", start, "moves", n_moves, "cell steps", sum(win.values()), "windows", len(win))
    for (q, w), v in sorted(win.items()):
        print("  %s %s %d" % (q, w, v))
    print("B or C reading 0 at a cell step:")
    for k, v in sorted(zero.items()):
        print("  %s %s: %d" % (k[0], k[1], v))
    print("a rule ends in C, or in B on a 0, with these cells from the head:")
    for k, v in sorted(handed.items()):
        print("  %s %s: %d" % (k[0], k[1], v))


if __name__ == "__main__":
    main()
