"""Two small neighbours right after a rebuild, the place where a halt can come from, in the four accelerated runs.

usage: python3 smallpairs.py check FILE        FILE from `../c/family print SEED COUNT`: compare each line with visit.py
       python3 smallpairs.py run NAME SECONDS  NAME twin, solid, sweep or drain: every rebuild after visit 2^8 that leaves
                                               neighbours x <= 8, e < 60 with separators 1 on both sides of x, and the
                                               first counters at the end
"""
import sys
import time

from accel import advance, schedules
from counters import step
from visit import HALT, STUCK, visit

START = {"twin": ([2, 2], ["0"]), "solid": ([1], []), "sweep": ([2], []), "drain": ([4], [])}


def check(name):
    n = halts = 0
    for line in open(name):
        a, b = line.split(":")
        a = list(map(int, a.split()))
        r = visit(a[0], list(zip(a[1::2], a[2::2])))
        if r in (HALT, STUCK):
            assert b.strip() == r, line
            halts += r == HALT
        else:
            b = list(map(int, b.split()))
            assert (b[0], list(zip(b[1::2], b[2::2]))) == (r[0], list(r[1])), line
        n += 1
    print("%d lists agree with visit.py, %d halts" % (n, halts))


def run(name, seconds):
    cs, ss = START[name]
    v, t0 = 1, time.time()
    while time.time() - t0 < seconds:
        decs, t, seen = schedules(cs, ss)
        for k in range(len(cs) - 1):
            for z in (decs[k].kth(cs[k]) if cs[k] else None, decs[k].kth(cs[k] + 1)):
                if z is not None and (t is None or z < t):
                    t = z
        cs = advance(cs, ss, t, decs)
        ss = ["0" if seen[k + 1] is not None and seen[k + 1] < t else s for k, s in enumerate(ss)]
        cs, ss, _, kind = step(cs, ss)
        v += t + 1
        if kind != "ordinary" and v >> 8:
            for i in range(1, len(cs) - 1):
                if ss[i - 1] == ss[i] == "1" and cs[i] <= 8 and cs[i + 1] < 60:
                    print("visit ~2^%d: %s rebuild leaves %d, %d behind the first %d counters" % (v.bit_length(), kind, cs[i], cs[i + 1], i))
    print("%s: visits ~2^%d, %d counters, the first ones %s" % (name, v.bit_length(), len(cs), cs[:6]))


if __name__ == "__main__":
    check(sys.argv[2]) if sys.argv[1] == "check" else run(sys.argv[2], float(sys.argv[3]))
