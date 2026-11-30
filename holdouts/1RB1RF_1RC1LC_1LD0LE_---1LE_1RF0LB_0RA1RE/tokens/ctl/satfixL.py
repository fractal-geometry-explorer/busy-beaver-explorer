"""SAT search for a closed tape language with a FIXED left automaton (prefix-exact + window, read from the far end
toward the head, as satctl.py) and an unknown right DFA of nR states. Uses satctl.parse/verify for the check.
usage: satfixL.py MACHINE m k nR [seconds]"""
import sys, time, json, itertools
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '../../../../tools/py'))
from satctl import parse, verify
from pysat.solvers import Cadical153
from pysat.formula import IDPool

def leftdfa(m, k):
    """states: '' blank; exact strings (from the first 1) up to length m+k; then (P, W); '!' if 00 seen (sink)."""
    idx = {}; order = []
    def sid(x):
        if x not in idx: idx[x] = len(order); order.append(x)
        return idx[x]
    def step(x, c):
        if x == '!': return '!'
        if x == '' : return '' if c == '0' else '1'
        if isinstance(x, str):
            y = x + c
            if '00' in y: return '!'
            return y if len(y) <= m + k else (y[:m], y[-k:])
        P, W = x; y = W + c
        if '00' in y[-2:]: return '!'
        return (P, y[-k:])
    sid(''); todo = ['']
    D = {}
    while todo:
        x = todo.pop()
        for c in '01':
            y = step(x, c)
            new = y not in idx
            j = sid(y)
            D[(idx[x], int(c))] = j
            if new: todo.append(y)
    n = len(order)
    DL = [[[D[(i, c)]] for c in (0, 1)] for i in range(n)]
    return DL, order

def build(M, DL, nR):
    T = parse(M); nL = len(DL); pool = IDPool(); cl = []
    dR = lambda i, c, j: pool.id(('dR', i, c, j))
    s = lambda q, l, r: pool.id(('s', q, l, r))
    for i in range(nR):
        for c in (0, 1):
            cl.append([dR(i, c, j) for j in range(nR)])
            for j in range(nR):
                for j2 in range(j + 1, nR): cl.append([-dR(i, c, j), -dR(i, c, j2)])
    cl.append([dR(0, 0, 0)])
    # symmetry breaking light: state j>0 must have some predecessor with smaller index
    for j in range(1, nR):
        cl.append([dR(i, c, j) for i in range(j) for c in (0, 1)])
    predL = {l: [(lp, c) for lp in range(nL) for c in (0, 1) if DL[lp][c][0] == l] for l in range(nL)}
    cl.append([s(0, 0, 0)])
    for (q, b), tr in T.items():
        P = lambda l, rp: pool.id(('P', q, b, l, rp))
        for l in range(nL):
            for r in range(nR):
                for rp in range(nR):
                    cl.append([-s(q, l, r), -dR(rp, b, r), P(l, rp)])
        if tr is None:
            for l in range(nL):
                for rp in range(nR): cl.append([-P(l, rp)])
            continue
        w, dirn, q2 = tr
        if dirn == 'R':
            for l in range(nL):
                l2 = DL[l][w][0]
                for rp in range(nR): cl.append([-P(l, rp), s(q2, l2, rp)])
        else:
            for l in range(nL):
                for rp in range(nR):
                    for r2 in range(nR):
                        for (lp, c) in predL[l]:
                            for r3 in range(nR):
                                cl.append([-P(l, rp), -dR(rp, w, r2), -dR(r2, c, r3), s(q2, lp, r3)])
    return pool, cl

if __name__ == '__main__':
    M = sys.argv[1]; m, k, nR = map(int, sys.argv[2:5])
    DL, order = leftdfa(m, k)
    t = time.time(); pool, cl = build(M, DL, nR)
    print('left states', len(DL), 'clauses', len(cl), flush=True)
    S = Cadical153(bootstrap_with=cl); ok = S.solve()
    if not ok: print(M, m, k, nR, 'UNSAT', round(time.time() - t, 1)); sys.exit(1)
    model = set(x for x in S.get_model() if x > 0)
    DR = [[[j for j in range(nR) if pool.id(('dR', i, c, j)) in model] for c in (0, 1)] for i in range(nR)]
    Ss = [(q, l, r) for q in range(6) for l in range(len(DL)) for r in range(nR) if pool.id(('s', q, l, r)) in model]
    print(M, m, k, nR, 'SAT', round(time.time() - t, 1), verify(M, DL, DR, Ss)); print(json.dumps({'m': m, 'k': k, 'DR': DR}))
