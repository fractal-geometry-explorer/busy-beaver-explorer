#!/usr/bin/env python3
"""The one distance that halts 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (busycoq/round/Halt.v): a walker with n digits that lacks w
to its maximum and has exactly 2 w + Z2(n) + 4 blanks before a mark halts.

1. Plain simulation (noroom.c) of a walker against 2 to 5 random marks: it halts before the next restart exactly when
   the walk meets this distance.  Half the cases have one gap chosen to hit it or to miss it by at most 12 cells.
   One exception, a halt less: a walker with one of its two least values (J = 2, 3 right after an
   overflow) at an odd mark never halts in this walk.
   Left out: walks that come down to 0 digits, and an odd mark with less than 4 blanks behind it.
2. The distance to a halt on the real run: least |z - (2 w + Z2(n) + 4)| by level, cycles 1 to LAST in the round model.
usage: halt_law_check.py [LAST=300]"""
import os, random, subprocess, sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import model, hyb
from h import *
sys.set_int_max_str_digits(0)
M, Z2 = model.M, lambda n: (8 * 4**n + 4) // 3
TA, TB = {-1: 2, 0: 2, 1: 3, 2: 3}, {-1: 3, 0: 2, 1: 3, 2: 2}
def walk(n, w, gaps):
    """does the walk meet the distance? None: not covered.  Second value: index of the last gap entered, blanks to the distance there"""
    i = 0; z = gaps[0]
    while True:
        if z // 2 <= w:
            w -= z // 2; odd = z % 2; i += 1; v = M(n) - w
            if i == len(gaps): return False, i, None
            z = gaps[i]
            if not odd: w = 4 * w + 5
            else:
                if z < 4: return None, i, None
                if 3 * v in (1 - 4**(n + 1), 4 - 4**(n + 1)): return False, i, None     # the two least values: no halt here
                w = 4 * w + 13; z -= 4
            n += 1; continue
        d = z - 2 * w - Z2(n) - 4
        if d >= 0: return d == 0, i, d
        if n <= 1: return None, i, d
        J = min(z // 2 - w, 4**n); z -= 2 * (w + J); w = 4**n - J; n -= 1
def case(rnd):
    n = rnd.choice((1, 2, 2, 3)); ds = [rnd.choice((-1, 0, 1, 2)) for _ in range(n)] + [rnd.choice((0, 1, 2))]
    v = 0
    for d in ds: v = 4 * v + d
    if v > M(n): return None
    w = M(n) - v; gaps = [rnd.randrange(2 * w + Z2(n) + 14) if rnd.random() < .7 else rnd.randrange(2 * w + 2)]
    for _ in range(rnd.randrange(1, 5)): gaps.append(rnd.randrange(8, rnd.choice((60, 200, 800))))
    if rnd.random() < .6:                       # move the gap where the walk ends towards the distance
        r, i, d = walk(n, w, gaps)
        if d is not None and gaps[i] - d >= 0: gaps[i] -= d - rnd.choice((0, 0, 0, 0, *range(-12, 13)))
        if gaps[i if i < len(gaps) else 0] < 0: return None
    toks = [3] + [t for d in ds for t in (TA[d], TB[d])]
    left = '111011011111011' + '1' * 70 + '0' + ''.join('0' + '1' * t for t in toks) + '01'
    return walk(n, w, gaps)[0], '%d,%d,%s %s %s' % (n, w, '-'.join(map(str, gaps)), left, ''.join('0' * g + '111111' for g in gaps))
rnd = random.Random(5); cases = [c for c in (case(rnd) for _ in range(30000)) if c and c[0] is not None]
def part(p):
    return subprocess.run(['./noroom', '30000000'], input='\n'.join(p), text=True, capture_output=True, check=True, cwd=HERE).stdout.splitlines()
with ThreadPoolExecutor(4) as ex: res = {l.split()[0]: l.split()[1] for r in ex.map(part, [[c[1] for c in cases[i::4]] for i in range(4)]) for l in r}
C = Counter(); bad = []
for p, l in cases:
    k = l.split()[0]; C['law met' if p else 'law not met', res[k]] += 1
    if res[k] != ('HALT' if p else 'RESTART') and res[k] != 'LIMIT': bad.append((k, p, res[k]))
print('walks:', {' '.join(k): v for k, v in C.items()}, 'exceptions:', bad[:12])
ok = not bad
last = int(sys.argv[1]) if len(sys.argv) > 1 else 300; best = {}; cnt = Counter()
def note(k):
    for e in model.LOG:
        if e[0] == 'near':
            n, d = e[1], abs(e[2]); cnt[n] += 1
            if n not in best or d < best[n][0]: best[n] = (d, k)
r = []; f = lambda x: str(x) if x < 10**7 else '4^%.2f' % (x.bit_length() / 2)
def run(r, a, b, cyc):
    for k in range(a, b + 1): model.LOG = []; r = cyc(r); note(k)
def real(r):
    try: return model.cycle(r)[0]
    except model.Arrive as x: note(0); model.LOG = []; return hyb.cycle(r, arr=x)[0]
run([], 1, last, lambda r: model.cycle(r)[0]); print('pure run, cycles 1 ..', last)
def show():
    global best
    print('  level: least distance (cycle):', ', '.join('%d: %s (%d)' % (n, f(d), k) for n, (d, k) in sorted(best.items())[:12]))
    q = sorted((int(d) * 1000 // 4**n, n, k) for n, (d, k) in best.items())
    print('  over all %d levels, least distance in 4^n (level, cycle):' % len(best), ', '.join('0.%03d (%d, %d)' % x for x in q[:4])); best = {}
show()
r = parse(open(os.path.join(HERE, 'seed_restart.txt')).read().split(' R: ')[1]); r[0][1] += 1
run(r, 90, last, real); print('real run, cycles 90 ..', last); show()
print('ALL OK' if ok else 'BAD'); sys.exit(not ok)
