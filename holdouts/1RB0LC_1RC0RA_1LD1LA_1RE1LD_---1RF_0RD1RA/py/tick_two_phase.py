# tick_two_phase.py XFROM XTO MMAX | ../c/tick_finish   (README, "Towards a proof for x >= 4")
# phase 1: word is a black box entered only in A; collect the context at every entry; print phase-2 cases
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tick_blackbox import TR, A, B, C, D, E, F
import itertools
def ctxs(x):
    ctx0 = (1, 0, 1, 0) + (1,) * (x - 2) + (0, 1, 0, 1, 0)
    seen = set(); todo = [ctx0]; vis = set()
    while todo:
        c = todo.pop()
        if c in seen: continue
        seen.add(c)
        for s in (B, C):
            t = list(c); h = 0; q = s
            while True:
                if h < 0: assert q == A, (x, c, q); todo.append(tuple(t)); break
                if h >= len(t): t.append(0)
                hi = max((i for i, v in enumerate(t) if v), default=-1)
                if q == C and t[h] == 0 and h > hi: vis.add(tuple(t[:hi + 1])); break
                assert (q, t[h]) in TR, ('halt in phase 1', x, c)
                w, d, q = TR[q, t[h]]; t[h] = w; h += d
    return seen, vis
X0, X1, MM = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
evens = [()] + [(a,) for a in (2, 4, 6, 8)] + list(itertools.product((2, 4, 6), repeat=2)) + [(2, 2, 2), (4, 2, 4)]
nctx = 0
for x in range(X0, X1 + 1):
    seen, vis = ctxs(x); nctx += len(seen)
    for c in seen:
        cs = ''.join(map(str, c))
        for m in range(2, MM + 1, 2):
            for ev in evens:
                w = '1' * m + '0' + ''.join('1' * e + '0' for e in ev)
                print('D', len(w), w + cs)
                print('E', len(w) + 1, w + '1' + cs)
print('contexts', nctx, file=sys.stderr)
