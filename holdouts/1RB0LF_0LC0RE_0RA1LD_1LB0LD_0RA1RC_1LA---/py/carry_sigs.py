"""Do the carry signatures of the tail stay bounded?  (leads-50-20261207 item 11)

Runs the tail model of `tailhash.py` (the excursions of `lean/ResetMap.lean`'s `Good`, carries skipped by Hashlife)
for PHASES phases and records every one-carry transform it builds.  A transform's pattern is the carry's signature:
the runs of the tail it reads, up to the deepest run it changes, with counts of at least 16 abstracted.  Then it
counts the distinct signatures, and the distinct windows of the last W runs of each (counts capped at C: exact
below C, one symbol from C on), cumulatively every 10 phases.

usage: python3 carry_sigs.py own|twin PHASES
"""
import collections
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tailhash as th  # noqa: E402


def run(which, K):
    X, T = th.start(which)
    H = th.Hash()
    pats, cur, orig = {}, [0], th.base

    def base(s):
        t = orig(s)
        k = (tuple(t.pat), t.endB)
        pats.setdefault(k, cur[0])
        return t
    th.base = base
    t0 = time.time()
    for k in range(K):
        cur[0] = k + 1
        X, T = th.phase(H, X, T)
        print('phase %d runs %d signatures %d (%.0f s)' % (k + 1, len(T), len(pats), time.time() - t0), flush=True)
    return pats


def table(pats, K):
    def ab(r, C):
        w, c = r
        return (w, 'L') if c == 'v' or c >= C else (w, c)
    for C, W in ((16, None), (2, 1), (2, 2), (2, 3), (4, 3), (2, 5), (8, 5)):
        first = {}
        for (pat, e), ph in pats.items():
            key = (tuple(ab(r, C) for r in (pat if W is None else pat[-W:])), e)
            first[key] = min(first.get(key, K + 1), ph)
        c = collections.Counter(first.values())
        row, cum = [], 0
        for ph in range(1, K + 1):
            cum += c.get(ph, 0)
            if ph % 10 == 0:
                row.append(cum)
        print('cap %s window %s: %s' % (C, 'all' if W is None else W, row))


if __name__ == '__main__':
    which, K = sys.argv[1], int(sys.argv[2])
    table(run(which, K), K)
