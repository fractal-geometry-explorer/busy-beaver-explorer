"""Closure of single units.  Start from given clusters; let the head arrive from either side, from the left in either of
the two phases the background allows (from the right the state is forced), and collect every cluster that comes out.
usage: python3 onebody.py state.pkl [MAXCLUSTERS]     (state.pkl: a checkpoint of longjob.py)"""
import sys, os, pickle, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macro2
from macro import Halt, TooFar, T
A, B, C, D = 0, 1, 2, 3
TH = 10
def arrivals(c):
    """(key, label) for every way the travelling head can arrive at the isolated cluster c."""
    f, l = c[0], c[-1]; n = len(c); out = []
    h = 1 - f                                   # bit under the head at the last cell of the left gap
    for s in ((A, B) if h == 1 else (A, D)):
        out.append(((bytes([1 - h, h, h]) + c + bytes([1 - l, l, 1 - l]), 2, s, False, False), 'L' + 'ABCD'[s]))
    h = 1 - l; s = C if h == 1 else B           # leftward travel: (C,1), (B,0)
    out.append(((bytes([1 - f, f, 1 - f]) + c + bytes([h, h, 1 - h]), 3 + n, s, False, False), 'R'))
    return out
_m = {}
def step(key):
    r = _m.get(key)
    if r is None:
        try: r = macro2.local2(key, TH)
        except Halt: r = 'HALT'
        except TooFar: r = 'FAR'
        _m[key] = r
    return r
def closure(start, limit):
    """start: set of (cluster, side).  The head returns on the side where it left: it cannot jump over a unit.
    When a meeting splits a cluster, the pieces keep that rule too: a piece left of the head is met from the right."""
    seen = dict((c, None) for c in start); q = collections.deque(start); halts = []; far = []; edges = {}
    while q and len(seen) < limit:
        c, side = q.popleft()
        for key, lab in arrivals(c):
            if lab[0] != side: continue
            r = step(key)
            if r == 'HALT': halts.append((c, lab)); continue
            if r == 'FAR': far.append((c, lab)); continue
            ex = r[4]; outs = [(x[1], ex) for x in r[6]]; edges[(c, lab)] = (ex, [o[0] for o in outs])
            for o in outs:
                if o not in seen: seen[o] = (c, lab); q.append(o)
    return seen, halts, far, edges, len(q)
if __name__ == '__main__':
    st = lambda c: ''.join(map(str, c))
    S = pickle.load(open(sys.argv[1], 'rb'))[0]; lim = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    cen = collections.Counter()
    for key, u in S.uses.items():
        r = S.memo[key]
        if not key[3] and not key[4]:
            for _, c in r[6]: cen[(c, r[4])] += u
    print('(cluster, side of the head) pairs seen in the run', len(cen))
    for name, start in (('the most common cluster', [cen.most_common(1)[0][0]]), ('all clusters of the run', list(cen))):
        seen, halts, far, edges, left = closure(start, lim)
        print('%s: %d pairs, %d open, %d halting arrivals, %d too far; longest %d' % (name, len(seen), left, len(halts), len(far), max(len(c) for c, s in seen)))
        for c, sd in list(seen) if len(seen) < 60 else []: print('   ', st(c), sd, {lab: (edges[(c, lab)][0], [st(o) for o in edges[(c, lab)][1]]) for k, lab in arrivals(c) if (c, lab) in edges and lab[0] == sd})
        for c, lab in halts[:12]: print('    HALT', st(c), lab, 'in run' if (c, lab[0]) in cen else '')
