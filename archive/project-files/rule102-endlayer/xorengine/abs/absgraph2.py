"""absgraph with stretches of regular odd groups merged into a free nonempty token S.

A regular odd group is kept exact only (a) directly before 3_0 or 3_2 (its partner), (b) among the last KE tokens.
Elsewhere it is merged: a . S = S, a . P = S . P for any other token P.  dec(S . w) yields (r, S . w) and (r, w) for
every odd class r.  Everything else as absgraph.py (key = first F, last R tokens and flags for long words)."""
import sys, os, collections, time
from absint import END, add, odd, regular, cls
import absgraph as AG
S = 'S'
KE = int(os.environ.get('KE', '4'))
ODD = ((1, 3), (3, 3), ('B1', 3), ('B3', 3))


def isreg(a):
    return a != S and regular(a)


class Graph2(AG.Graph):
    def length(self, k):
        if k is None:
            return 0
        return len(k[1]) if k[0] == 'W' else 99

    def flagT(self, k):
        return False

    def flags(self, a, ck):
        return (False,)

    def cons(self, a, ck):
        if isreg(a) and ck is not None and self.length(ck) >= KE:
            f = ck[1][0]
            if f not in ((3, 0), (3, 2)):
                if f == S:
                    return ck                          # a . S = S
                if isreg(f):
                    pass
                a = S
        return AG.Graph.cons(self, a, ck)


class Abs2(AG.Abs):
    def dec(self, k):
        out = []
        for a, c in AG.Abs.dec(self, k):
            if a == S:
                for r in ODD:
                    out.append((r, k))
                    out.append((r, c))
            else:
                out.append((a, c))
        return out


def explore(F, R, log=sys.stdout, maxround=10 ** 9):
    g = Graph2(F, R); A = Abs2(g)
    start = AG.word_key(g, [cls((2, END))])
    reach = {start}
    rnd = 0
    while True:
        for t in reach:
            A.need(t)
        A.run(log=log, every=20000)
        new = set()
        for t in list(reach):
            for U in list(A.G[t]):
                new |= A.splits(U)
        grown = bool(g.changed)
        rnd += 1
        n0 = len(reach); reach |= new
        print('round', rnd, 'reach', len(reach), 'G', len(A.G), 'nodes', len(g.edges),
              'edges', sum(len(v) for v in g.edges.values()), 'halts', len(A.halts), 'unc', sum(A.unc.values()),
              '%.0fs' % (time.time() - T0), flush=True, file=log)
        if A.halts:
            for q, p, y in A.halts[:3]:
                print('  HALT at node', q, 'front', p, file=log)
        if (len(reach) == n0 and not grown and not A.work) or rnd >= maxround or A.halts:
            break
    return g, A, reach


T0 = time.time()
if __name__ == '__main__':
    F, R = int(sys.argv[1]), int(sys.argv[2])
    g, A, reach = explore(F, R, maxround=int(os.environ.get('MAXROUND', '1000')))
    print('unc', dict(A.unc))
    import pickle
    pickle.dump((dict(g.edges), dict(A.G), reach, A.halts, dict(A.unc)), open(os.environ.get('OUT', 'ag2.pkl'), 'wb'))
