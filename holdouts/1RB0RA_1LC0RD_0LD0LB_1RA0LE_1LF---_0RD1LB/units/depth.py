"""The exact language of phase words behind k units, as a minimal automaton, for k = 0, 1, 2, ...
Level 0 is the left edge.  Level k+1: any unit of the closed set, in any position mod 4, fed with any word of level k.
Letters are phase differences (rhythm.py), so no gap length enters; units never touch here.
All words of all choices of units and gaps are covered: a proof about long gaps, not a sample.
usage: python3 depth.py KMAX MAXSTATES PREFIX      (writes PREFIX0.txt, PREFIX1.txt, ... for groups.cpp and rhythmcheck.c)"""
import sys, os, collections, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rhythm, onebody
from macro import RPH
# a unit at rest: (clusters, gaps, side, x) with x = position of its first cell mod 4 (phases are absolute)
TR = {}
def unit_step(u, ph):
    """head comes: ph = absolute phase if from the left, None if from the right.  -> (unit, out phase or None) or None"""
    key = (u, ph); r = TR.get(key, 0)
    if r != 0: return r
    c, g, side, x = u
    if not c:                                  # nothing left of the unit: the head passes
        r = ((c, g, 'R', 0), ph) if side == 'L' else ((c, g, 'L', 0), None)
    else:
        if side == 'L':
            s, bit = RPH[(ph + x - 1) % 4]
            if bit != 1 - c[0][0]: TR[key] = None; return None
            hd = (0, 'L', s)
        else: hd = (len(c) - 1, 'R', 2 if c[-1][-1] == 0 else 1)
        # phase relative to the first cell of the group: index - position; absolute position = x + relative
        off = 0; cc, gg = c, g
        while True:
            q = rhythm.run1('M', cc, gg, *hd); assert q not in ('H', 'F')
            cc, gg, p0, w = q; gg = tuple(y if y < 44 else 40 + y % 4 for y in gg)      # a piece that drifts away: gap kept mod 4
            if w == 'L': r = ((cc, gg, 'L', (x + off + p0) % 4 if cc else 0), None); break
            if w[0] == 'R': r = ((cc, gg, 'R', (x + off + p0) % 4 if cc else 0), (w[1] - (x + off)) % 4); break
            off += p0; hd = w
    TR[key] = r; return r
def determinise(starts, succ, cap):
    """succ(nfa state) -> list of (letter or None, state).  Returns a minimal automaton: list of dicts letter -> state"""
    clo = {}
    def closure(S):
        out = set(S); q = list(S); let = collections.defaultdict(set)
        while q:
            for a, y in sc(q.pop()):
                if a is None:
                    if y not in out: out.add(y); q.append(y)
                else: let[a].add(y)
        return let
    cache = {}
    def sc(x):
        r = cache.get(x)
        if r is None: r = cache[x] = succ(x)
        return r
    ids = {frozenset(starts): 0}; q = collections.deque(ids); D = []
    while q:
        S = q.popleft(); row = {}
        for a, T in closure(S).items():
            T = frozenset(T)
            if T not in ids:
                ids[T] = len(ids); q.append(T)
                if len(ids) > cap: return None
            row[a] = ids[T]
        D.append(row)
    cls = [0] * len(D); k = 1                 # all states accept; minimise by refinement
    while True:
        sig = {}; new = [sig.setdefault((cls[i], tuple(sorted((a, cls[j]) for a, j in D[i].items()))), len(sig)) for i in range(len(D))]
        if len(sig) == k: break
        cls, k = new, len(sig)
    M = [None] * k
    for i in range(len(D)): M[cls[i]] = {a: cls[j] for a, j in D[i].items()}
    # canonical numbering
    order = {cls[0]: 0}; q = [cls[0]]
    for i in q:
        for a in sorted(M[i]):
            if M[i][a] not in order: order[M[i][a]] = len(order); q.append(M[i][a])
    return [{a: order[M[i][a]] for a in sorted(M[i])} for i in q]
def included(A, B):
    """every word of A is a word of B"""
    seen = {(0, 0)}; q = [(0, 0)]
    for i, j in q:
        for a, y in A[i].items():
            if a not in B[j]: return False
            if (y, B[j][a]) not in seen: seen.add((y, B[j][a])); q.append((y, B[j][a]))
    return True
def words(A, n):
    S = {('', 0)}
    for _ in range(n): S = {(w + str(a), y) for w, i in S for a, y in A[i].items()}
    return {w for w, _ in S}
def level(A, units, cap):
    """words sent on by one unit fed with the words of A.  A None for the left edge itself.
    nfa state: (state of A, last input phase, unit, last output phase)"""
    starts = [(0, None, u, None) for u in units]
    def succ(z):
        i, p, u, o = z
        if u[2] == 'R':
            v, e = unit_step(u, None); return [(None if e is None or o is None else (e - o) % 4, (i, p, v, o if e is None else e))]
        out = []
        # the first arrival has no phase before it: any phase, and no letter is read
        for p2, j in ([((p + d) % 4, j) for d, j in A[i].items()] if p is not None else [(e, i) for e in range(4)]):
            r = unit_step(u, p2)
            if r is None: continue
            v, e = r
            if e is None: out.append((None, (j, p2, v, o)))
            elif o is None: out.append((None, (j, p2, v, e)))      # the first letter only fixes the phase
            else: out.append(((e - o) % 4, (j, p2, v, e)))
        return out
    return determinise(starts, succ, cap)
if __name__ == '__main__':
    kmax = int(sys.argv[1]); cap = int(sys.argv[2])
    # level 0: the edge
    def esucc(z):
        c, x, o = z; r = rhythm.run1('E', (c,), (), 0, 'R', 2 if c[-1] == 0 else 1); cc, gg, p0, w = r
        while w[0] != 'R': raise RuntimeError(w)
        e = (w[1] - x) % 4; v = (cc[0], (x + p0) % 4, e)
        return [(None if o is None else (e - o) % 4, v)]
    E0 = determinise([(bytes([1]), 0, None), (bytes([1, 1]), 0, None)], esucc, cap); print('level 0 (left edge):', E0)
    open(sys.argv[3] + '0.txt', 'w').write(str(len(E0)) + '\n' + '\n'.join(' '.join(str(r.get(a, -1)) for a in range(4)) for r in E0) + '\n')
    base = sorted(onebody.closure([(bytes([1, 1, 1, 0, 0]), 'L')], 1000)[0]); units = [((c,), (), s, x) for c, s in base for x in range(4)]
    A = E0; levels = [A]; t0 = time.time()
    for k in range(1, kmax + 1):
        A = level(A, units, cap)
        if A is None: print('level %d: more than %d subsets, stopped (%.0f s)' % (k, cap, time.time() - t0)); break
        inc = [j for j, B in enumerate(levels) if included(A, B)]; levels.append(A)
        print('level %d: minimal automaton %d states; words of length 6: %d, 10: %d; contains level below %s; contained in levels %s  (%.0f s)' % (k, len(A), len(words(A, 6)), len(words(A, 10)), included(levels[-2], A), inc, time.time() - t0), flush=True)
        open('%s%d.txt' % (sys.argv[3], k), 'w').write(str(len(A)) + '\n' + '\n'.join(' '.join(str(r.get(a, -1)) for a in range(4)) for r in A) + '\n')
