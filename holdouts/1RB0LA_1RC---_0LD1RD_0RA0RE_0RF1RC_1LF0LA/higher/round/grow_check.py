#!/usr/bin/env python3
"""The growth law of Clean.v and Grow.v on random tapes, with outer.py: behind k full levels stands a random tape, half of
them with a first gap close to the lead gap of the next level.  Checked on each tape:
  - the level begins (its own lead gap) after at most 3 visits;
  - 2(h + 1) + 4 visits later it is full, with its own staircase, where h + 1 is its number of marks.

Usage: python3 grow_check.py [levels=5] [tapes=400] [seed=1]
Tapes on which a walker meets a failed condition are counted, not checked (the law says nothing about them)."""
import sys, random
import outer
from outer import Level, p4, walker, state
from emerge_check import rnd
if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1:]] + [5, 400, 1][len(sys.argv) - 1:]; R = random.Random(a[2])
    L = Level(13, 8684, 57667301); bad = 0
    for k in range(a[0]):
        N, w0 = L.N, L.w0; d = L.T0 - 3 * N - 14; ok = failed = near = 0; most = 0
        lead = 2 * w0 - N + 15
        for i in range(a[1]):
            t = rnd(N, R)
            if i % 2: t[-1] = 2 * w0 + R.randrange(-N + 15, 13)
            if i % 4 == 1: t[-1] = 2 * w0 + 11 - 2 * (N // 8) - R.randrange(0, 9); t.insert(-1, int(p4(N) * R.uniform(2, 4)))
            try:
                s = 0
                while True:
                    _, t = walker(L.T0, w0, N, t); t[-1] -= d; s += 1
                    if t[-1] == lead: break
                    if s == 3: bad += 1; print('DOES NOT BEGIN', k); break
                    near += w0 >= (t[-1] - 11) // 2
                most = max(most, s)
                for _ in range(2 * (L.h + 1) + 4): _, t = walker(L.T0, w0, N, t); t[-1] -= d
                t[-1] += d
                if state(L, t) != ('odd', L.h + 1): bad += 1; print('NOT FULL', k, state(L, t))
                ok += 1
            except outer.Fail: failed += 1
        print('level', k, 'digits', N, 'marks', L.h + 1, ': tapes that follow the law', ok, '- a walker fails', failed,
              '- level begins after at most', most, 'visits - gaps close to the lead gap', near, flush=True)
        L = Level(2 * N + 3, L.Tf, L.wf)
    print('ALL MATCH' if not bad else 'MISMATCH')
