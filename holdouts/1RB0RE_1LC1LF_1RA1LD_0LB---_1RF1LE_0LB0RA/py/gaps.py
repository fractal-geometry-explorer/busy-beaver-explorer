"""The scale of the dangerous gaps, for both starts of the table: where on the tape can a halt still come from?

A halt needs a digit x that dies after a neighbour in phase K(y, x) = 1 with drift Delta(x, z) = 2, 6 or 10.  This lists
every pair (K = 1, x dies before both neighbours) the first time its Delta is seen and compares Delta with
sweeps / 4^p, p the number of digits right of z: the number of carries that z's place has taken so far.  It also checks
Delta(x, z) = 4 K(x, z) - 6 mod 16 at every pair of standard digits, and counts the signs of Delta at births.

usage: python3 gaps.py own|twin SECONDS      own: this machine; twin: 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---
       (240 seconds reach about 10^1040 sweeps)
"""
import math
import sys
import time
from collections import Counter

import hunt
from hunt import E, MT, OLD, S, Run

PH = {"S0": 0, "S1": 1, "S2": 2, "S3": 3}


def pair(l, r):
    """K and Delta of neighbours l r = (wall, run), as in lean/Events.lean of the twin"""
    p, q, up = PH[l[0]], PH[r[0]], lambda d: d[1] + (PH[d[0]] >= 2)
    return (p + up(r)) % 4, 4 * up(r) + 2 - 4 * (4 * up(l) + 2 - p)


def log(n):
    return math.log10(n) if n < 10 ** 300 else n.bit_length() * math.log10(2)


def main():
    twin = sys.argv[1] == "twin"
    if twin:
        E.S = OLD
        for steps, cells in hunt.nd.twin.direct_samples(OLD, 1e6):
            a = OLD.parse_cells(cells)
            if a and all(w in MT.STD for w, _ in a[1]):
                last = a
        a = last
    else:
        a = hunt.start(1e6)[1]
    run, t, seen, births, checked = Run(E, a[1], a[2], a[3], 0, 0, jumps=False), time.time(), {}, Counter(), 0
    while time.time() - t < float(sys.argv[2]):
        if run.step():
            print("STOP")
            break
        D = run.D
        ks = [pair(l, r) if l[0] in PH and r[0] in PH else None for l, r in zip(D, D[1:])]
        for k in ks:
            if k:
                assert k[1] % 16 == (4 * k[0] - 6) % 16
                checked += 1
        for i in range(1, len(ks)):
            if ks[i - 1] and ks[i] and ks[i - 1][0] == 1 and ks[i - 1][1] < 0 < ks[i][1]:
                seen.setdefault(ks[i][1], (log(run.sw), len(D) - 2 - i))
        if run.L == 1 and D[-1][0] == "S1" and ks[-1]:
            births["K = %d, Delta %s 0" % (ks[-1][0], "<" if ks[-1][1] < 0 else ">")] += 1
    print(sys.argv[1], f"no halt in {run.events} events, 10^{log(run.sw):.0f} sweeps, {len(run.D)} digits; "
          f"Delta = 4K - 6 mod 16 at all {checked} pairs")
    print("  births:", dict(births))
    late = {d: x for d, x in seen.items() if x[0] > 30}
    ratio = Counter(math.floor(log(d) - (s - p * math.log10(4))) for d, (s, p) in late.items())
    print(f"  {len(late)} dangerous gaps after 10^30 sweeps; Delta / (sweeps / 4^p) by powers of 10:", sorted(ratio.items()))
    far = sorted((log(d) / s, f"Delta 10^{log(d):.0f} at 10^{s:.0f} sweeps, sweeps/4^p = 10^{s - p * math.log10(4):.0f}") for d, (s, p) in late.items())
    print("  smallest for their depth:", *[x for _, x in far[:4]], sep="\n    ")
    print("  cycles until the top digits run out:", ["%.3g" % (r / 4 ** i) for i, (_, r) in enumerate(run.D[1:13])])


if __name__ == "__main__":
    main()
