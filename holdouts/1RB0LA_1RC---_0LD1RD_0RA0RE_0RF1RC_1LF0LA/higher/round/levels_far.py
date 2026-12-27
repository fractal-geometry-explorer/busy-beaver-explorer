#!/usr/bin/env python3
"""What lies behind a level while it fills up: levels 0..j-1 full, level j empty, then an endless gap.

Usage: python3 levels_far.py [j=1] [restarts=36] [full]
Prints, for each restart with the lower levels all even, the number of digits of the walker and (with "full") the tape
behind the lower levels: S<n> is a staircase of n gaps, other entries are gaps, 2^e+d or c*2^e. The 2^(j+1) - 1 restarts
that only turn the lower levels are skipped, as in levels_grow.py."""
import sys, io, contextlib
j = int(sys.argv[1]) if len(sys.argv) > 1 else 1; K = int(sys.argv[2]) if len(sys.argv) > 2 else 36
sys.argv = ['levels_grow', str(j - 1)]
with contextlib.redirect_stdout(io.StringIO()): import levels_grow as G
import model
model.LOG = None
FULL = 'full' in sys.orig_argv
def num(x):
    b = x.bit_length()
    if x < 10**6: return str(x)
    for e in (b - 1, b):
        d = x - (1 << e); a = abs(d); l = a.bit_length()
        if a < 1 << (e - 2): return '2^%d%s%s' % (e, '+' if d >= 0 else '-', a if a < 10**9 else '%.4f*2^%d' % ((a >> max(0, l - 50)) / 2.0 ** (min(l, 50) - 1), l - 1))
    return '%.4f*2^%d' % ((x >> max(0, b - 50)) / 2.0 ** (min(b, 50) - 1), b - 1)
def words(r):
    out = []; i = 0
    while i < len(r):
        if r[i:i + 4] == model.E:
            m = 1
            while out and out[-1] == 2 * 4 ** (m + 1) - 2: out.pop(); m += 1
            out.append('S%d' % m); i += 4; continue
        out.append(r[i][1]); i += 2
    return ' '.join(x if type(x) is str else num(x) for x in out)
L0, L1 = G.low[0], G.low[1]; k = 0; seq = []
delta = G.length(L1) - G.length(L0) - 24 * (2 ** (j + 1) - 1)
r = L1 + [[0, 1 << (2 ** (j + 5) * 64)], [1, 6]]
while k < K:
    r, _, st = model.cycle(r); r = G.plain(r)
    if r[:len(L0)] != L0: continue
    k += 1; seq.append(st['n'])
    if FULL: print(k, 'digits', st['n'], '|', words(r[len(L0):]))
    r = L1 + [[0, r[len(L0)][1] - delta]] + r[len(L0) + 1:]
print('level', j, '(%d digits, full at c = %s): digits of the walkers' % (2 ** (j + 4) - 3, {0: 11, 1: 27, 2: 57, 3: 121}.get(j)), seq)
