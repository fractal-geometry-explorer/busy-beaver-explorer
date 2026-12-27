"""Sets of rhythms that no further unit can leave, so that they cover any number of units in front.
A set is given by its words of length N: every rhythm all of whose stretches of length N are listed is allowed.  Start
with the left edge, feed the set through one more unit (depth.py) and add what is new, until nothing is new.
The one-shot units 111 and 000 are left out, then allowed at most 1, 2, ... times in all, anywhere in the row.
usage: python3 closedset.py N MAXONESHOTS PREFIX [L|R]    (head at the start left or right of all units; default R)
writes PREFIX0.txt, PREFIX1.txt, ... (automata for groups4.cpp and rhythmcheck.c), one for each number of one-shot units"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import depth, onebody
ONE = {bytes([1, 1, 1]), bytes([0, 0, 0])}
def automaton(F, n):
    """states: the last n-1 letters (all letters at the start)"""
    fac = {w[i:j] for w in F for i in range(n) for j in range(i + 1, n + 1)}
    ids = {'': 0}; q = ['']; D = []
    for h in q:
        row = {}
        for l in '0123':
            w = h + l
            if w in fac:
                t = w if len(w) < n else w[1:]
                if t not in ids: ids[t] = len(ids); q.append(t)
                row[int(l)] = ids[t]
        D.append(row)
    return D
def grams(A, n):
    S = {('', i) for i in range(len(A))}
    for _ in range(n): S = {(w + str(a), y) for w, i in S for a, y in A[i].items()}
    return {w for w, _ in S}
if __name__ == '__main__':
    n, tmax, side = int(sys.argv[1]), int(sys.argv[2]), sys.argv[4] if len(sys.argv) > 4 else 'R'; cap = 300000
    base = sorted(onebody.closure([(bytes([1, 1, 1, 0, 0]), 'L')], 1000)[0])
    every = [((c,), (), s, x) for c, s in base for x in range(4) if s == side]; usual = [u for u in every if u[0][0] not in ONE]
    edge = [{0: 1, 2: 2}, {2: 2}, {0: 1}]; F = set(); D = None; t0 = time.time()
    for t in range(tmax + 1):
        new = [edge] if t == 0 else [depth.level(D, every, cap)]
        if new[0] is None: sys.exit('too big')
        F |= grams(new[0], n)
        while True:
            D = automaton(F, n); B = depth.level(D, usual, cap)
            if B is None: sys.exit('too big')
            G = F | grams(B, n)
            if G == F: break
            F = G
        assert all(depth.included(X, D) for X in (edge, new[0], B))
        print('head %s, words of length %d, at most %d one-shot units: closed, %d words, automaton %d states (%.0f s)' % (side, n, t, len(F), len(D), time.time() - t0), flush=True)
        open('%s%d.txt' % (sys.argv[3], t), 'w').write(str(len(D)) + '\n' + '\n'.join(' '.join(str(r.get(a, -1)) for a in range(4)) for r in D) + '\n')
