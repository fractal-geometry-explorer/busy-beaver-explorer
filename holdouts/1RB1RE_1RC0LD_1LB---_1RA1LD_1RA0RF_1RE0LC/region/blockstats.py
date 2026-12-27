"""Statistics of the block length k over a run: reads the "k depth" lines of fastround.c on stdin.

    gcc -O2 -o /tmp/fastround fastround.c && /tmp/psim 1000 1 /tmp/L1e3.txt
    /tmp/fastround /tmp/L1e3.txt 30000000 0 | python3 blockstats.py          # 2 minutes, needs numpy, 2 GB of memory
"""
import sys, collections
import numpy as np

ks = np.array([int(line.split(' ', 1)[0]) for line in sys.stdin], dtype=np.int64)
a = np.diff(ks)
print("rounds", len(a), "gain", (a == 1).sum(), "none", (a == 0).sum(), "loss", (a == -1).sum(), "other", ((a < -1) | (a > 1)).sum())
cs = np.concatenate([[0], np.cumsum(a)])
for w in (10, 20, 30, 50, 100, 200, 500, 1000):
    s = cs[w:] - cs[:-w]
    print("change over %4d rounds: min %d mean %.2f std %.2f" % (w, s.min(), s.mean(), s.std()))
f = ks - np.minimum.accumulate(ks[::-1])[::-1]
print("words still to be lost before the block is back (last 2000 rounds dropped):", np.bincount(f[:-2000]))
s = ''.join('L0G'[x + 1] for x in a)
for pat in ('L0', '00', 'LLLL', 'LGLL', '0GLL'):
    print(pat, s.count(pat))
idx = [i for i in range(len(s) - 2) if s[i:i + 3] == 'LLL']
gaps = collections.Counter(min(int(cs[y] - cs[x + 3]), 12) for x, y in zip(idx, idx[1:]))
print("LLL:", len(idx), "; change between the end of one LLL and the start of the next (12 = 12 or more):", sorted(gaps.items()))
