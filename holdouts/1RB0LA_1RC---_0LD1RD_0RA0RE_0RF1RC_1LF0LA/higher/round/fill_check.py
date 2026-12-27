#!/usr/bin/env python3
"""The tapes of Fill.v (put, ev, od), written out from its definitions, against the round model.

Usage: python3 fill_check.py [full levels in front=3] [pure cycles=400]
Fill.v proves in Coq how a level fills up behind full levels.  Here, behind 0 .. n full levels, every count m of the
level goes through model.cycle: the even level with m marks must become the odd one with m + 1 marks and a gap shorter
by takes(m); the odd one must become the even one with a gap of at least takes(m) + 11 behind it.  The lower levels are
set to all odd before each visit (near_end_check.py covers the restarts between).  Then the pure run: which tapes begin
with full levels and a level that is filling up."""
import sys
import model
from near_end_check import G, stair, gz, levels, tape_of, plain
def even(N, m): return gz(1, N, 16 * (N + 10), m)
def odd(N, m): return gz(-1, N, 4 * (N + 10), m) + stair(N)
def put(ls, bits, r): return tape_of(ls, bits, r[0][1], r[2:])
def ev(N, w, m, r): return G(2 * w + 2 * N + 39) + even(N, m) + r
def od(N, w, m, r): return G(2 * w - N + 15) + odd(N, m) + r
def takes(N, m):
    q, z = divmod(16 ** m * (N + 10) - N, 5); assert z == 0
    Z2, z = divmod(2 * 4 ** (N + 1) + 4, 3); assert z == 0
    return 2 * 4 ** (N + 1) - 2 * (24 * q + 4 * N + 3) + Z2 + 9
if __name__ == '__main__':
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 3; K = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    bad = n = out = 0
    for k in range(top + 1):
        *ls, (N, h, w, _) = levels(k + 1); zero, one = [0] * (k + 1), [1] * (k + 1)
        for m in range(h + 1):
            assert 32 * 16 ** m * 4 * (N + 10) <= 23 * 4 ** (N + 1)                      # fits
            t = takes(N, m)
            for g, r in ((t, []), (t + 1, G(7)), (t + 12345, G(3) + G(8)), (3 * 4 ** (N + 3), stair(9) + G(50))):
                a, _, _ = model.cycle(put(ls, one, ev(N, w, m, G(g) + r))); n += 1
                b = plain(model.norm(put(ls, zero, od(N, w, m + 1, G(g - t) + r))))     # norm drops a gap of 0
                if plain(a) != b: bad += 1; print('DIFFERS even', k, m, g - t)
            for i, r in enumerate((G(1 << (8 * N)), G(11) + G(1 << (8 * N)), G(12) + G(1 << (8 * N)), G(4 ** N + 11) + G(4 ** N + 2) + G(1 << (8 * N)))):
                try: a = plain(model.cycle(put(ls, one, od(N, w, m, r)))[0]); n += 1
                except model.Fail:                      # the walker met a failed condition behind the level: not covered
                    assert i > 0; out += 1; continue
                b = put(ls, zero, ev(N, w, m, []))
                if a[:len(b)] != b or a[len(b)][1] < t + 11: bad += 1; print('DIFFERS odd', k, m)
        print('level', k, 'digits', N, 'marks 0 ..', h, 'done', flush=True)
    print('visits compared', n, '- walkers that do not die behind the level:', out)
    two = levels(3); pre = {}
    for k in (0, 1):
        N, h, w, _ = two[k]
        for x in range(2 ** (k + 1)):
            bits = [x >> i & 1 for i in range(k + 1)]
            for m in range(h + 2):
                if m <= h: pre[k, x, 2 * m] = put(two[:k], bits, ev(N, w, m, []))
                pre[k, x, 2 * m - 1] = put(two[:k], bits, od(N, w, m, []))
    r = []; seen = {0: [], 1: []}
    for c in range(1, K + 1):
        r = plain(model.cycle(r)[0])
        for (k, x, m), p in pre.items():
            if r[:len(p)] == p and r[len(p)][0] == 0: seen[k].append((c, m))
    for k in (0, 1):
        s = sorted(set(m for _, m in seen[k])); print('pure run: level', k, 'in one of these forms on', len(set(c for c, _ in seen[k])), 'of the cycles', seen[k][0][0], 'to', K, '- counts', s[0], '..', s[-1])
    print('ALL MATCH' if not bad else 'MISMATCH')
