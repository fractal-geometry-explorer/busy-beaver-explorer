#!/usr/bin/env python3
"""Margins of the round model on the pure run (lone walkers from blank tape right of L0, no main-counter remains).

Usage: python3 margins.py [cycles=3000]     (3000 cycles: about 3 minutes)
A walker with n digits that reaches its maximum with J half-cells of gap left is safe if J >= 2n+5 ('over'),
or if it is the regular short case handled by 'overe'. An odd mark needs K >= 2n+5. Prints, per level, the
smallest J - (2n+5), the short-case values and the smallest odd margins, and checks the closed forms
observed at the ruler levels n = 2^(j+3) - 3."""
import sys
from collections import defaultdict
import model
sys.set_int_max_str_digits(0)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
r = []; mn = {}; cnt = defaultdict(int); oe = defaultdict(set); od = {}; small = defaultdict(set)
for k in range(1, N + 1):
    model.LOG = []
    r, steps, st = model.cycle(r)
    for e in model.LOG:
        if e[0] == 'over':
            n, I, m = e[1], e[2], e[3]; cnt[n] += 1
            if n not in mn or m < mn[n][0]: mn[n] = (m, I, k)
            if I < 10**12: small[n].add(I)
        elif e[0] == 'overe': oe[e[1]].add(e[2])
        elif e[0] == 'odd':
            if e[1] not in od or e[2] < od[e[1]]: od[e[1]] = e[2]
f = lambda x: x if x < 10**9 else '4^%.2f' % (x.bit_length() / 2)
print('level  arrivals  min J-(2n+5)  that J  first cycle')
for n in sorted(mn): print(n, cnt[n], f(mn[n][0]), f(mn[n][1]), mn[n][2])
print('short case (overe) J by level:', {n: sorted(v) for n, v in sorted(oe.items())})
print('smallest odd margin K-(2n+5) by level:', {n: f(v) for n, v in sorted(od.items())})
ok = True
ok &= min(v[0] for v in mn.values()) == 4 and mn[5][0] == 4
for n, v in oe.items(): ok &= v == {n + 14} and (n + 3) & (n + 2) == 0
for n in od:
    if (n + 3) & (n + 2) == 0: ok &= od[n] == 2
    else: ok &= od[n] > 10**6
for n in (29, 61, 125):          # ruler levels: J_0 = 19(n+3)+137, J_{i+1} = 16 J_i + 3(n+3) - 39
    if n in small:
        J = 19 * (n + 3) + 137; seen = 0
        while J < 10**12: ok &= J in small[n]; seen += 1; J = 16 * J + 3 * (n + 3) - 39
        ok &= len(small[n]) == seen
print('CLOSED FORMS HOLD' if ok else 'MISMATCH'); sys.exit(0 if ok else 1)
