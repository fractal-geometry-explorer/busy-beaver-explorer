#!/usr/bin/env python3
"""What happens to a walker of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA that arrives at the remains WITHOUT room?

Plain simulation (noroom.c), no model.  Every walker with n digits -1..2 (last digit not -1) arrives with 1 blank left at
remains of m digits.  All return to the restart, none halts.  The rest of the staircase that the walker did not
use stays on the tape behind the new remains.  `second`: a second walker (random, 0 or 1 blank left) against these tapes.
usage: noroom_check.py [second]"""
import os, random, subprocess, sys, itertools
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hyb
HERE = os.path.dirname(os.path.abspath(__file__))
TA, TB = {-1: 2, 0: 2, 1: 3, 2: 3}, {-1: 3, 0: 2, 1: 3, 2: 2}
def remains(m):
    return '1111111011111101110011111111' if m == 1 else ''.join(str(a) * b for a, b in hyb.rem_rule(m))
def value(ds):
    v = 0
    for d in ds: v = 4 * v + d
    return v
def walker(ds):       # the restart's blocks, a wall of 42 cells and the walker
    toks = [3] + [t for d in ds for t in (TA[d], TB[d])]
    return '111011011111011' + '1' * 40 + '0' + ''.join('0' + '1' * t for t in toks) + '01'
def words(n):
    return [ds for ds in itertools.product((-1, 0, 1, 2), repeat=n) if ds[-1] != -1]
def room(m, n, v):    # Absorbed.room for 1 blank left
    return 8 * 4**n <= 4**m * (40 * 4**n + 30 * v - 220 - 64 * 4**m)
def simulate(lines, limit):
    def part(p):
        return subprocess.run([os.path.join(HERE, 'noroom'), str(limit)], input='\n'.join(p), text=True, capture_output=True, check=True).stdout.splitlines()
    with ThreadPoolExecutor(4) as ex: out = [l.split() for r in ex.map(part, [lines[i::4] for i in range(4)]) for l in r]
    assert len(out) == len(lines)
    return out
lines, behind = [], 0
for m, n in [(1, 2), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3), (5, 3), (2, 4), (5, 4), (4, 4), (6, 4)]:
    for ds in words(n):
        if not room(m, n, value(ds)): lines.append('m%d,n%d,v%d %s 0%s' % (m, n, value(ds), walker(ds), remains(m)))
for m, n, c in [(3, 4, 30), (4, 5, 25), (5, 6, 40), (6, 7, 12)]:   # around the value where the walker just fails to pass the last marks
    for ds in words(n):
        v = value(ds)
        if abs(v - (14 + 4**(m + 1) - 4 - 2 * (4**n - 1) // 3) // 2) <= c and not room(m, n, v):
            lines.append('m%d,n%d,v%d %s 0%s' % (m, n, v, walker(ds), remains(m)))
out = simulate(lines, 10**9)
print('arrivals without room:', dict(Counter(o[1] for o in out)))
tapes = {}
for i, res, _, runs in out:
    r = [tuple(map(int, x.split('^'))) for x in runs.strip(',').split(',')]
    while r[0] != (1, 7): r = r[1:]
    if r[-1] == (1, 4): behind += 1; tapes[''.join(str(a) * b for a, b in r)] = i
print('  with a rest of the staircase behind the new remains:', behind)
ok = all(o[1] == 'RESTART' for o in out)
if 'second' in sys.argv:
    rnd = random.Random(1); L = sorted(tapes.items(), key=lambda x: len(x[0]))[:275]; lines = []
    for tp, i in L:
        for z in (0, 1):
            for n in (2, 3, 4, 5):
                for _ in range(2):
                    ds = [rnd.choice((-1, 0, 1, 2)) for _ in range(n - 1)] + [rnd.choice((0, 1, 2))]
                    lines.append('%s/z%d,n%d,v%d %s %s' % (i, z, n, value(ds), walker(ds), '0' * z + tp))
    c = Counter(o[1] for o in simulate(lines, 12000000)); print('second walker, 12 million steps each:', dict(c)); ok &= c['HALT'] == c['EDGE'] == 0
print('ALL OK' if ok else 'FAILED'); sys.exit(not ok)
