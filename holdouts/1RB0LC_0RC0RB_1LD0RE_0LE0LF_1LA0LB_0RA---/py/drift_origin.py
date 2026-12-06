"""Where the new drifts of an F05 run come from (fifth pass, 6 Dec 2026).

At each left-end event the drifts d_i = t_(i+1) - 5 t_i of the list (every neighbouring pair, first block included)
are compared with those of the event before.  A drift that is new is classed as
  shift: within 16 of an old drift (small corrections at carries),
  sum:   within 64 of the sum of two old neighbouring drifts (a merge: the block between them ran out),
  other: anything else (births at the tail, merges near the ends).
It also prints which residues of all drifts seen occur modulo small moduli.
usage: python3 drift_origin.py MACHINE STEPS
"""
import collections, sys
import fast
m = sys.argv[1]; N = float(sys.argv[2])
h, r, s = fast.run(m, N)
top = h.top
D = lambda l: [l[i + 1] - 5 * l[i] for i in range(len(l) - 1)]
C = collections.Counter(); off = collections.Counter(); seen = set()
for e in range(1, len(top)):
    da, db = D(top[e - 1][2]), D(top[e][2])
    seen.update(db[1:-1])
    old = set(da)
    sums = {da[i] + da[i + 1] for i in range(len(da) - 1)}
    for x in db:
        if x in old:
            continue
        if any(abs(x - y) <= 16 for y in da):
            C['shift'] += 1
        else:
            near = [x - y for y in sums if abs(x - y) <= 64]
            if near:
                C['sum'] += 1; off[min(near, key=abs)] += 1
            else:
                C['other'] += 1
print(m, 'left-end events', len(top), 'new drifts', dict(C))
print('sum law offsets new - (d_(j-1) + d_j):', sorted(off.items()))
for M in (8, 16, 32, 64, 9, 27, 81, 25, 125, 7, 11, 13, 72, 144):
    S = {d % M for d in seen}
    want = set(range(0, M, 2)) if M % 2 == 0 else set(range(M))
    print('mod', M, len(S), 'of', len(want), 'missing', sorted(want - S))
