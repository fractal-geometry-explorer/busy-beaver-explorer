"""1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF: are the n-cell patterns of the left part enough to protect the block?

1. Runs the move table (runsim.py) for STEPS plain steps and collects, at every fifth wall visit, all n-cell
   patterns of the tape left of the last 12 cells before the block, and at every visit the three runs before the
   gap at the moment B stands on it (the way a visit ends).
2. Builds SAMPLES random left parts of about 120 cells from those patterns (each next cell uniform among the
   cells the patterns allow), keeps those whose last three runs are one of the real endings, puts a gap, a block
   of 40 ones and `0 1 0 1111` behind them, starts B on the gap and counts the cells the block loses before the
   head is behind it again.
Prints the number of patterns and endings, and the losses with their counts.

    python3 random_left.py [n [STEPS [SAMPLES]]]      (default 16 3e7 40000; about 6 minutes)
"""
import sys, random
from collections import defaultdict, Counter
from runsim import macro, T

def collect(n, STEPS):
    t = defaultdict(int); p = 0; q = 'A'; done = 0; hi = 0; S = set(); E = set(); nv = 0
    while done < STEPS:
        op, oq = p, q
        name, p, q, k = macro(t, p, q); done += k
        if oq == 'B' and name == 'B gap' and t[op + 1] and t[op - 1]:
            j = op + 1
            while t[j]: j += 1
            if j - op > 12 and [t[j + i] for i in range(9)] == [0, 1, 0, 1, 1, 1, 1, 0, 0]:
                j = op - 1; r = []
                while len(r) < 3:
                    e = j
                    while t[j]: j -= 1
                    r.append(min(e - j, 9)); j -= 1
                E.add(tuple(r))
        if name == 'A 00' and p > hi - 3 and done > 100_000:
            while t[hi + 1] or t[hi + 2]: hi += 1
            if [t[hi - i] for i in range(8)] == [1, 1, 1, 1, 1, 0, 1, 0]:
                nv += 1
                if nv % 5 == 0:
                    lo = min(i for i in t if t[i])
                    s = ''.join(str(t[i]) for i in range(lo - 2, hi - 12))
                    S.update(s[i:i + n] for i in range(len(s) - n + 1))
    return S, E

def gen(S, G, n, L):
    while True:
        w = random.choice(G)
        while len(w) < L:
            o = [c for c in '01' if w[-n + 1:] + c in S]
            if not o: break
            w += random.choice(o)
        if len(w) < L: continue
        w = w.rstrip('0')
        while len(w) > n and w[-n + 1:] + '0' not in S: w = w[:-1].rstrip('0')
        if len(w) > n + 20: return [int(c) for c in w]

def last3(u):
    r = []; k = len(u) - 1
    while len(r) < 3 and k >= 0:
        e = k
        while k >= 0 and u[k]: k -= 1
        r.append(min(e - k, 9)); k -= 1
    return tuple(r)

def loss(u, N=40):
    cells = u + [0] + [1] * N + [0, 1, 0, 1, 1, 1, 1]
    off = 60; t = {i + off: c for i, c in enumerate(cells)}
    bs = off + len(u) + 1; be = bs + N; p = bs - 1; q = 'B'; first = bs
    for _ in range(3000000):
        tr = T[q, t.get(p, 0)]
        if tr is None: return 'halt'
        w, d, q = tr; t[p] = w; p += d
        if p >= be + 1: return first - bs
        if bs - 2 <= p <= first + 3:
            k = be - 1
            while t.get(k, 0) == 1: k -= 1
            first = max(first, k + 1)
    return 'timeout'

if __name__ == '__main__':
    a = sys.argv[1:] + [None] * 3
    n = int(a[0] or 16); S, E = collect(n, int(float(a[1] or 3e7)))
    print(len(S), 'patterns of', n, 'cells;', len(E), 'endings')
    random.seed(1); G = sorted(S); res = Counter()
    for _ in range(int(a[2] or 40000)):
        u = gen(S, G, n, 120)
        if last3(u) in E: res[loss(u)] += 1
    print(sorted(res.items(), key=str))
