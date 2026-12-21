"""Run-level closed tape languages by SAT, for the Good condition (no halting constraint).

Each side automaton reads its half of the tape from the far end toward the head.  Its cell-level states are
BL (only 0s so far) and (s, c, b): s a state of an unknown run-level DFA, c the length class of the current run
(1..T-1 exact, T..T+3 = T + (len - T) mod 4, T a multiple of 4), b the last letter read.  Reading x:
  BL,0 -> BL;  BL,1 -> (0,1,1)
  (s,c,b), x != b -> (s, inc c, x)              (the run goes on)
  (s,c,b), x == b -> (delta(s, (c, startbit)), 1, x)   (a doubled cell ends the run)
Only delta is unknown (one-hot per side).  Unknown set S of abstract configurations (q, l, r); closure as in
tools/py/satctl.py; halting transitions are allowed; excluded: q in BADQ, l = BL, r with b = 1.

usage: runsat.py TM START nL nR T
"""
import sys, time, json
from pysat.solvers import Cadical153
from pysat.formula import IDPool

def parse(m):
    T = {}
    for qi, part in enumerate(m.split('_')):
        for b in (0, 1):
            tr = part[3*b:3*b+3]
            T[(qi, b)] = None if tr[0] in '-H' else (int(tr[0]), tr[1], 'ABCDEF'.index(tr[2]))
    return T

class Side:
    def __init__(self, tag, n, Tc, pool):
        self.tag, self.n, self.T, self.pool = tag, n, Tc, pool
        self.classes = list(range(1, Tc + 4))
        self.states = ['BL'] + [(s, c, b) for s in range(n) for c in self.classes for b in (0, 1)]
        self.idx = {x: i for i, x in enumerate(self.states)}
        self.letters = [(c, sb) for c in self.classes for sb in (0, 1)]
    def inc(self, c):
        T = self.T
        if c < T - 1: return c + 1
        if c == T - 1: return T
        return T + (c - T + 1) % 4
    def d(self, s, a, s2):
        return self.pool.id(('d' + self.tag, s, a, s2))
    def succ(self, st, x):
        """list of (literal or None for 'always', successor state)"""
        if st == 'BL':
            return [(None, 'BL')] if x == 0 else [(None, (0, 1, 1))]
        s, c, b = st
        if x != b:
            return [(None, (s, self.inc(c), x))]
        sb = b ^ ((c - 1) & 1)
        a = (c, sb)
        return [(self.d(s, a, s2), (s2, 1, x)) for s2 in range(self.n)]
    def dfa_clauses(self):
        cl = []
        for s in range(self.n):
            for a in self.letters:
                cl.append([self.d(s, a, s2) for s2 in range(self.n)])
                for i in range(self.n):
                    for j in range(i + 1, self.n):
                        cl.append([-self.d(s, a, i), -self.d(s, a, j)])
        return cl

def build(m, start, nL, nR, Tc, badq=(0, 1)):
    TM = parse(m); pool = IDPool(); cl = []
    L = Side('L', nL, Tc, pool); R = Side('R', nR, Tc, pool)
    cl += L.dfa_clauses() + R.dfa_clauses()
    S = lambda q, l, r: pool.id(('S', q, l, r))
    nl, nr = len(L.states), len(R.states)
    # predecessor tables: pred[side][(state_index, x)] = [(lit, pred_index)]
    def preds(side):
        P = {}
        for i, st in enumerate(side.states):
            for x in (0, 1):
                for lit, s2 in side.succ(st, x):
                    P.setdefault((side.idx[s2], x), []).append((lit, i))
        return P
    def succs(side):
        return {(i, x): [(lit, side.idx[s2]) for lit, s2 in side.succ(st, x)] for i, st in enumerate(side.states) for x in (0, 1)}
    PR = preds(R); SL = succs(L); SR = succs(R); PL = preds(L)
    def C(*lits):
        c = [l for l in lits if l is not None]
        cl.append(c)
    cl.append([S(start, 0, 0)])
    for q in badq:
        for r, st in enumerate(R.states):
            if st != 'BL' and st[2] == 1:
                cl.append([-S(q, 0, r)])
    for (q, b), tr in TM.items():
        if tr is None:
            continue
        w, dirn, q2 = tr
        P = lambda l, rp: pool.id(('P', q, b, l, rp))
        for r in range(nr):
            for lit, rp in PR.get((r, b), []):
                for l in range(nl):
                    C(-S(q, l, r), -lit if lit else None, P(l, rp))
        if dirn == 'R':
            for l in range(nl):
                for lit, l2 in SL[(l, w)]:
                    for rp in range(nr):
                        C(-P(l, rp), -lit if lit else None, S(q2, l2, rp))
        else:
            Y = lambda l, r2: pool.id(('Y', q, b, l, r2))
            Z = lambda lp, c, r2: pool.id(('Z', q, b, lp, c, r2))
            for rp in range(nr):
                for lit, r2 in SR[(rp, w)]:
                    for l in range(nl):
                        C(-P(l, rp), -lit if lit else None, Y(l, r2))
            for l in range(nl):
                for c in (0, 1):
                    for lit, lp in PL.get((l, c), []):
                        for r2 in range(nr):
                            C(-Y(l, r2), -lit if lit else None, Z(lp, c, r2))
            for r2 in range(nr):
                for c in (0, 1):
                    for lit, r3 in SR[(r2, c)]:
                        for lp in range(nl):
                            C(-Z(lp, c, r2), -lit if lit else None, S(q2, lp, r3))
    return pool, cl, L, R

if __name__ == '__main__':
    m, start, nL, nR, Tc = sys.argv[1], 'ABCDEF'.index(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    t = time.time()
    pool, cl, L, R = build(m, start, nL, nR, Tc)
    print('clauses', len(cl), 'vars', pool.top, round(time.time() - t, 1), flush=True)
    sol = Cadical153(bootstrap_with=cl)
    ok = sol.solve()
    print('SAT' if ok else 'UNSAT', round(time.time() - t, 1), flush=True)
    if ok:
        model = set(x for x in sol.get_model() if x > 0)
        out = {}
        for side in (L, R):
            out[side.tag] = {str((s, a)): [s2 for s2 in range(side.n) if side.d(s, a, s2) in model]
                             for s in range(side.n) for a in side.letters}
        print(json.dumps(out))
