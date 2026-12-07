"""Halting odds of 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD from its odd-stretch starts.

lean/Odd.lean (halts_iff_start): the machine halts iff the phase map reaches a pass start PS 0 h with
h = 2^(t+3) - 2t - 5.  Such pass starts with odd c (odd-stretch starts) are rare; c/oddstarts.c lists them.
Heuristic: the starts fall at a steady rate lam per doubling of the width W = c0, spread evenly in log W, so a given
odd value h is hit with chance lam * 2 / (h ln 2); summing over the family members above the current width gives
the expected number of future halts.

usage: python3 py/odds.py OUTPUT_OF_ODDSTARTS   (e.g. ./oddstarts 100000000000 > o.txt)
"""
import math, sys

rows = [l.split() for l in open(sys.argv[1]) if l.startswith('start')]
c0 = [int(r[6]) for r in rows]
last = open(sys.argv[1]).read().split('last ')[-1].split()
a, m, c = int(last[1]), int(last[2]), int(last[3])
W = 2 * a + 2 * m + c if last[0] == 'Q' else 2 * a + c          # width 2a + c of the run now (Q: R 10s, m 11s)
span = math.log2(W) - math.log2(c0[0])
lam = (len(c0) - 1) / span
h = lambda t: 2 ** (t + 3) - 2 * t - 5
fut = sum(lam * 2 / (h(t) * math.log(2)) for t in range(0, 400) if h(t) > W)
past = sum(lam * 2 / (h(t) * math.log(2)) for t in range(0, 400) if h(t) <= W)
nxt = sum(lam * 2 / (h(t) * math.log(2)) for t in range(0, 400) if W < h(t) <= 1000 * W)
print(f"{len(c0)} odd-stretch starts, width now {W:.3e} (2^{math.log2(W):.2f}); rate {lam:.3f} per doubling")
print(f"expected family hits so far {past:.2f} (seen 0); from now on {fut:.2e} (log10 {math.log10(fut):.1f}); "
      f"in the next 1000x of width (= 1000x the phases) {nxt:.2e}")
close = sorted(((abs(x - h(min(range(60), key=lambda t: abs(h(t) - x)))) / x, x) for x in c0))[:5]
print("closest relative misses |c0 - h| / c0:", ", ".join(f"{x} ({r:.4f})" for r, x in close))
