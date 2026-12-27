"""All cycles of the left edge with the first m units, for every kind of unit and every gap class mod 4.
The gaps are long (kept mod 4, with the total change counted).  Nothing from beyond unit m matters: a head that leaves
unit m to the right comes back in one state only.  Pieces that a unit sheds and takes back are
kept; two units may also merge or vanish, then the cycle found has fewer gaps.
usage: python3 prefixorbits.py state.pkl M"""
import sys, os, collections, itertools, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macro2, onebody, twobody as t
from macro import Halt, TooFar
B = 10**6; st = lambda c: ''.join(map(str, c))
S0 = pickle.load(open(sys.argv[1], 'rb'))[0]; m = int(sys.argv[2])
MEMO = dict((k, v) for k, v in S0.memo.items() if k[3])
edges = {}                                     # what the left edge can look like, from the run
for k, r in S0.memo.items():
    if k[3]: edges[r[6][0][1]] = 1
U = sorted({c for c, s in onebody.closure([(bytes([1, 1, 1, 0, 0]), 'L')], 1000)[0] if s == 'R'})
def step(cl, gap, k, side, s):
    """returns the next head position; the right neighbour of unit m is a dummy far away"""
    S = macro2.Sim2.__new__(macro2.Sim2); S.TH = 10; S.memo = MEMO; S.uses = {}; S.steps = 0
    S.cl = list(cl) + [b'\1']; S.gap = list(gap) + [B]; S.k = k; S.side = side; S.s = s
    S.meet()
    cl2 = tuple(S.cl[:-1]); g2 = tuple(S.gap[:-1])
    if S.k == len(S.cl) - 1: return cl2, g2, None
    return cl2, g2, (S.k, S.side, S.s)
def visit(cl, gap):
    """the head comes from the right onto the last unit; run until it leaves to the right again."""
    hd = (len(cl) - 1, 'R', 2 if cl[-1][-1] == 0 else 1); v = 0
    for _ in range(10**4):
        if hd[0] == 0: v += 1
        cl, gap, h = step(cl, gap, *hd)
        if h is None: return cl, gap, v
        hd = h
    return None
FARG = 1000
def norm(cl, gap): return cl, tuple(g if g < FARG else B + (g - B) % 4 for g in gap)
def orbit(cl, gap, known, limit=20000):
    """follow with true gaps; stop when the normal form repeats.  returns (value, normal forms passed)"""
    seen = {}; hist = []; v = 0
    while len(hist) < limit:
        key = norm(cl, gap)
        if key in known: return known[key], list(seen)
        if key in seen:
            i = seen[key]; c0, g0, v0 = hist[i]
            return ('cycle', 'bounces %d' % (len(hist) - i), 'edge visits %d' % (v - v0), 'gaps ' + ' '.join('%+d' % (a - b) for a, b in zip(gap, g0))), list(seen)
        seen[key] = len(hist); hist.append((cl, gap, v))
        try: r = visit(cl, gap)
        except Halt: return ('HALT',), list(seen)
        except TooFar: return ('too far',), list(seen)
        if r is None: return ('no return',), list(seen)
        cl, gap, dv = r; v += dv
    return ('no repeat',), list(seen)
known = {}; end = collections.Counter()
print('edge forms', [st(e) for e in edges], 'units (head on the right)', len(U), [st(u) for u in U])
n = 0
for e in edges:
    for u in itertools.product(U, repeat=m):
        c = (e,) + u
        for g in itertools.product(range(4), repeat=m):
            if all(t.par_ok(c[i][-1], c[i + 1][0], B + g[i]) for i in range(m)):
                val, ks = orbit(c, tuple(B + x for x in g), known); n += 1; end[val] += 1
                for k in ks: known[k] = val
print('m=%d: %d starts, %d states; where they end:' % (m, n, len(known)))
for v, k in end.most_common(60): print('  %6d ' % k, ', '.join(v))
