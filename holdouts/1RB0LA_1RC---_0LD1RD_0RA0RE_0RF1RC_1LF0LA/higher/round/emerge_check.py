#!/usr/bin/env python3
"""The law of Emerge.v on random tapes: behind 0 .. n-1 full levels stands a random tape; the walkers go through it with
outer.py, and after s + 2m visits the next level must stand there with m exact odd marks, m = 0 .. h + 1.

Usage: python3 emerge_check.py [levels=3] [tapes=300] [seed=1]
Tapes on which a walker meets a failed condition are counted, not checked (the law says nothing about them).  The first
visits of every tape are also compared with model.cycle, restart by restart with all lower bits odd."""
import sys, random
import model, outer
from outer import p4, INF, Level, walker, state
from near_end_check import levels, tape_of, G, stair, plain
def rnd(N, R):
    t = []
    for _ in range(R.randrange(1, 9)):
        if R.random() < .3: t.append(('S', R.randrange(2, 2 * N))); t.append(p4(R.randrange(3, 3 * N)) + R.randrange(11, 99))
        else: t.append(max(40, int(p4(R.randrange(4, 2 * N)) * R.uniform(1, 4)) + R.randrange(-9, 9)))
    if type(t[0]) is tuple: t = t[1:]
    return [INF] + t[::-1] + [int(p4(N + 1) * R.uniform(.1, 4)) + R.randrange(9)]
def runs(t, inf):
    r = []
    for x in reversed(t): r += stair(x[1] + 1) if type(x) is tuple else G(inf if x == INF else x)
    return r
if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1:]] + [3, 300, 1][len(sys.argv) - 1:]; R = random.Random(a[2])
    L = Level(13, 8684, 57667301); bad = 0
    for k in range(a[0]):
        N = L.N; d = L.T0 - 3 * N - 14; ok = failed = cmp = 0; ls = levels(k)
        for _ in range(a[1]):
            t = rnd(N, R); g = t[-1]; s = 1 if g >= 2 * L.w0 + 4 * N + 21 else 2 if g <= 2 * L.w0 - 2 * N else None
            if s is None: continue
            try:
                for v in range(1, 2 * L.h + 3 + s):
                    if v <= 3 and k < 3:                      # the same visit in the round model
                        big = 1 << 40 * N; r = plain(model.cycle(tape_of(ls, [1] * (k + 1), t[-1], runs(t[:-1], big)))[0])
                    _, t = walker(L.T0, L.w0, N, t); t[-1] -= d
                    if v <= 3 and k < 3:
                        p = tape_of(ls, [0] * (k + 1), t[-1], runs(t[:-1], 0)); p = p[:-2]; cmp += 1
                        if r[:len(p)] != p: bad += 1; print('outer.py and model.py differ', k, v)
                    t[-1] += d; st = state(L, t); t[-1] -= d
                    if v >= s and (v - s) % 2 == 0 and not (st and st[0] in ('odd', 'odd?') and st[1] >= (v - s) // 2): bad += 1; print('DIFFERS', k, v, st)
                ok += 1
            except (outer.Fail, model.Fail): failed += 1
        print('level', k, 'digits', N, 'marks up to', L.h + 1, ': tapes that follow the law', ok, '- a walker fails', failed, '- visits compared with model.py', cmp, flush=True)
        L = Level(2 * N + 3, L.Tf, L.wf)
    print('ALL MATCH' if not bad else 'MISMATCH')
