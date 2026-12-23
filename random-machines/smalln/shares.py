"""Exact shares of N-state machines by fate, in the three random models, from smalln output files.
usage: shares.py out_file [out_file ...]   (several files for one N are added: the task split of N = 5)"""
import sys, json
from fractions import Fraction as F
from collections import defaultdict

def load(paths):
    cnt = defaultdict(int); hl = defaultdict(int); N = None; meta = []
    for p in paths:
        for line in open(p):
            if line.startswith('# smalln'):
                N = int(line.split('N=')[1].split()[0])
            if line.startswith('#'): meta.append(line.rstrip()); continue
            a = line.split()
            if a[0] == 'class': cnt[(a[1], int(a[2]))] += int(a[3])
            elif a[0] == 'hlog2': hl[(int(a[1]), int(a[2]))] += int(a[3])
    return N, cnt, hl, meta

def models(N, cnt):
    """return {model: {class: Fraction}} and the exact machine counts of the Busy Beaver count"""
    out = {'busy_beaver': defaultdict(F), 'independent': defaultdict(F), 'one_halt': defaultdict(F)}
    counts = defaultdict(int)
    for (c, k), m in cnt.items():
        h = 1 if c == 'halt' else 0
        out['busy_beaver'][c] += m * F(1, 4 * N + 4) ** k * F(4, 4 * N + 4) ** h
        out['independent'][c] += m * F(1, 4 * N + 1) ** (k + h)
        counts[c] += m * 4 ** h * (4 * N + 4) ** (2 * N - k - h)
        if not h:   # a halt-free leaf that uses k of the 2N transitions: halts iff the halting transition is one of them
            w = m * F(1, 4 * N) ** k
            out['one_halt']['halt'] += w * F(k, 2 * N)
            out['one_halt'][c] += w * F(2 * N - k, 2 * N)
    return out, counts

def mean_used(N, cnt):
    """E|U| over halt-free machines, and the distribution of |U|"""
    d = defaultdict(F)
    for (c, k), m in cnt.items():
        if c != 'halt': d[k] += m * F(1, 4 * N) ** k
    return sum(k * w for k, w in d.items()), d

if __name__ == '__main__':
    N, cnt, hl, meta = load(sys.argv[1:])
    out, counts = models(N, cnt)
    tot = (4 * N + 4) ** (2 * N)
    assert sum(counts.values()) == tot, (sum(counts.values()), tot)
    for mname, d in out.items(): assert sum(d.values()) == 1, mname
    print(f'N={N}  machines (Busy Beaver count) = {tot}')
    print('  counts:', dict(counts))
    for mname, d in out.items():
        print(f'  {mname:12s}', '  '.join(f'{c}={float(v):.6f}' for c, v in sorted(d.items())))
    eu, dist = mean_used(N, cnt)
    print(f'  E|U| = {float(eu):.6f}  x = E|U|/2N = {float(eu / (2 * N)):.6f}')
