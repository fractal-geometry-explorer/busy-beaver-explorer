"""Collisions of two units.  Two clusters c1, c2 from the closed set of onebody.py, every gap from 10 to GMAX cells, the
head left of both, between them or right of both.  Outside the pair the head may come back in every phase the
background allows, on the side where it left.  Explore every configuration in which some gap is at most GMAX;
configurations whose gaps all exceed GMAX are dropped after recording their clusters.
usage: python3 twobody.py [GMAX] [MAXSTATES]"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macro2, onebody
from macro import Halt, TooFar
A, B, C, D = 0, 1, 2, 3; TH = 10; FAR = 10**6
MEMO = {}
def par_ok(l, f, g): return (g % 2 == 1) == (l == f)   # gap starts with 1-l, ends with 1-f
def succ(st):
    """st = (clusters, gaps, k, side, s), k = index of the cluster about to be met."""
    cl, gap, k, side, s = st
    S = macro2.Sim2.__new__(macro2.Sim2); S.TH = TH; S.memo = MEMO; S.uses = {}; S.steps = 0
    S.cl = [b'\1'] + list(cl) + [b'\1']; S.gap = [FAR] + list(gap) + [FAR]; S.k = k + 1; S.side = side; S.s = s
    S.meet()
    n = len(S.cl) - 2; cl2 = tuple(S.cl[1:-1]); g2 = tuple(S.gap[1:-1])
    if S.k == 0: return cl2, g2, 'L'
    if S.k == len(S.cl) - 1: return cl2, g2, 'R'
    return cl2, g2, (S.k - 1, S.side, S.s)
def heads(cl, where):
    if where == 'L':
        return [(0, 'L', s) for s in ((A, B) if cl[0][0] == 0 else (A, D))]
    return [(len(cl) - 1, 'R', C if cl[-1][-1] == 0 else B)]
def starts(U, gmax):
    for c1, s1 in U:
        for c2, s2 in U:
            for g in range(TH, gmax + 1):
                if s1 == s2:
                    if par_ok(c1[-1], c2[0], g):
                        for h in heads((c1, c2), s1): yield ((c1, c2), (g,)) + h, (c1, c2, g, s1 + s2)
                elif s1 == 'R' and s2 == 'L':       # head between, about to meet either: one side of it already swept
                    if not par_ok(c1[-1], c2[0], g):
                        for s in ((A, B) if c2[0] == 0 else (A, D)): yield ((c1, c2), (g,), 1, 'L', s), (c1, c2, g, 'RL')
                        yield ((c1, c2), (g,), 0, 'R', C if c1[-1] == 0 else B), (c1, c2, g, 'RL')
def split(cl, g, w, gmax):
    """cut the configuration at every gap longer than gmax; yields (clusters, gaps, where the head is)."""
    a = 0; n = len(cl); h = None if w in ('L', 'R') else w[0]
    for i in range(n):
        if i == n - 1 or g[i] > gmax:
            c = cl[a:i + 1]; gg = g[a:i]
            if h is None: yield c, gg, w
            elif i < h: yield c, gg, 'R'
            elif a > h: yield c, gg, 'L'
            elif h == a and w[1] == 'L' and a > 0: yield c, gg, ('in', (0, 'L', w[2]))   # arriving from a cut gap
            elif h == i and w[1] == 'R' and i < n - 1: yield c, gg, ('in', (h - a, 'R', w[2]))
            else: yield c, gg, ('in', (h - a, w[1], w[2]))
            a = i + 1
def explore(U, gmax, limit):
    """groups: clusters with all inner gaps <= gmax.  A lone cluster is a group too."""
    par = {}; q = collections.deque(); halts = []; far = 0; groups = {}
    def add(cl, g, w, src):
        for c, gg, ww in split(cl, g, w, gmax):
            if ww in ('L', 'R'):
                if (c, gg, ww) in groups: continue
                groups[(c, gg, ww)] = src; hs = heads(c, ww)
            else: hs = [ww[1]]
            for h in hs:
                st = (c, gg) + h
                if st not in par: par[st] = src; q.append(st)
    for st, src in starts(U, gmax):
        if st not in par: par[st] = src; q.append(st)
    n0 = len(par)
    while q and len(par) < limit:
        st = q.popleft()
        try: cl, g, w = succ(st)
        except Halt: halts.append(st); continue
        except TooFar: far += 1; continue
        if cl: add(cl, g, w, st)
    return par, halts, far, groups, len(q), n0
if __name__ == '__main__':
    st = lambda c: ''.join(map(str, c)); gmax = int(sys.argv[1]) if len(sys.argv) > 1 else 13; lim = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    U = set(onebody.closure([(bytes([1, 1, 1, 0, 0]), 'L')], 1000)[0])
    par, halts, far, groups, left, n0 = explore(U, gmax, lim)
    print('gmax %d: %d units, %d starts, %d states, %d open, %d halts, %d too far; %d table entries' % (gmax, len(U), n0, len(par), left, len(halts), far, len(MEMO)))
    lone = set((c[0], w) for c, g, w in groups if len(c) == 1)
    print('groups %d by size %s; lone clusters %d, not among the units %d; longest cluster %d' % (len(groups), sorted(collections.Counter(len(c) for c, g, w in groups).items()), len(lone), len(lone - U), max(len(x) for c, g, w in groups for x in c)))
    root = collections.Counter()
    for h in halts:
        x = h
        while len(x) == 5: x = par[x]
        root[(st(x[0]), x[2], st(x[1]), x[3])] += 1
    for h in halts[:6]: print('   HALT', [st(c) for c in h[0]], h[1:])
    for r, v in root.most_common(12): print('   from', r, v)
