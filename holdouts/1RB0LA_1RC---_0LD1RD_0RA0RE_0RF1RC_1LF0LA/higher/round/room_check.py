#!/usr/bin/env python3
"""The hypotheses of busycoq/round/Absorbed.v at the merges of the real run of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA.

At every arrival of a walker at the remains: the remains have the form of Join.remains (tokens 3, 2, w with a carry 4 only
at every second place, final blanks s <= 2, and the exact value), and the walker has room (Absorbed.room).
usage: room_check.py FIRST_RESTARTS.txt [LAST]   (RESTART lines of sim2 for the merges up to restart 89, then on from
seed_restart.txt to cycle LAST, default 1000)"""
import os, sys
from h import *
import hyb, model
def V(ts):
    a = 0
    for t in ts: a = -2 * a + t - 2
    return a
def remains(W):
    """digit count m of the remains 1^7 Es(3 :: 2 :: w) 0^s 1^7, with all conditions of Join.remains checked"""
    assert W[0] == [1, 7], W[:3]
    ts = []; s = 0; z = 0; R = [list(x) for x in W[1:]]
    if R[-1][0] == 0: R.pop()
    for i, (b, k) in enumerate(R):
        if b == 0: z = k; continue
        if i == len(R) - 1:
            k -= 7; assert k >= 0 and k % 3 == 0
            if k == 0: s = z; break
        assert k % 3 == 0; ts += [z + 2] + [2] * (k // 3 - 1); z = 0
    assert all(2 <= t <= 4 for t in ts) and ts[:2] == [3, 2] and s <= 2 and len(ts) % 2 == 1, (ts[:5], s, len(ts))
    assert all(t < 4 or i % 2 == 1 for i, t in enumerate(ts + [4])), 'place of a carry'
    m = (len(ts) - 1) // 2
    assert 3 * (4 * V(ts + [s + 2]) - sum(ts) - s) == 8 - 6 * m - 32 * 4 ** m, 'value'
    return m
def show(k, r, a):
    n, v, z = a.st['n'], a.st['v'], a.zz % 2
    m = remains([list(x) for x in r[a.i + 1:]]); q = 4 ** n
    room = 5 * q <= 4 ** m * (4 * q + 3 * v - 6) if z == 0 else 8 * q <= 4 ** m * (40 * q + 30 * v - 220 - 64 * 4 ** m)
    print('cycle', k, 'walker', n, 'digits, value/4^n %.3f,' % (v * 1000 // q / 1000), 'blanks left', z, 'remains', m, 'digits,', 'room' if room and n >= 3 else 'NO ROOM', flush=True)
    return room and n >= 3
ok = True
lines = [l for l in open(sys.argv[1]) if l.startswith('RESTART')]
for k in range(1, min(len(lines) + 1, 90)):
    r = parse(lines[k - 1].split(' R: ')[1]); r[0][1] += 1
    try: model.cycle(r)
    except model.Arrive as a:
        if len(r) > a.i + 1: ok &= show(k, r, a)
    except model.Fail as e: print('cycle', k, 'not in the model:', e)
r = parse(open(os.path.join(HERE, 'seed_restart.txt')).read().split(' R: ')[1]); r[0][1] += 1
for k in range(90, int(sys.argv[2]) + 1 if len(sys.argv) > 2 else 1001):
    try: r = model.cycle(r)[0]
    except model.Arrive as a:
        ok &= show(k, r, a); r = hyb.cycle(r, arr=a)[0]
print('ALL OK' if ok else 'BAD'); sys.exit(not ok)
