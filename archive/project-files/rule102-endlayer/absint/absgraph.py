"""Abstract interpretation of the tail map G under every parity input, on a graph of derived words.

A node stands for a set of words (tails or rests of tails).  Its edges (a, child) say: a . (any word of child)
is in the set; (a, None) is the one-token word a.  Nodes are identified by a key computed from the first token and
the child's key; words with the same key share a node, which is the only over-approximation (widening).
G is the least fixpoint of the recursive laws (lawcheck.py; endlaws.py plus two cases) on this graph, sizes as
classes (1..4 exact, B0..B3 = residue mod 4 above).  A halt is an even group (gap 3) in a first slot followed by 1_0.

Key: (first F tokens, last R tokens, flags) for long words, the word itself for words of at most F + R tokens.
flags: T = the word is (3 mod 4 regular)* 1 1_0 ... ; extra flags pluggable.
"""
import sys, collections, time, os
from absint import END, scls, reps, add, odd, regular, cls, half_ones, sh

ONE = (1, 3)


class Graph:
    def __init__(self, F, R):
        self.F, self.R = F, R
        self.edges = collections.defaultdict(set)
        self.info = {}                     # key -> (length capped, flags)
        self.changed = set()

    def key_of(self, a, ck):
        """key of a . w for w in node ck (ck None: the word a)"""
        if ck is None:
            return ('W', (a,))
        if ck[0] == 'W':
            w = (a,) + ck[1]
            if len(w) <= self.F + self.R:
                return ('W', w)
            return ('L', w[:self.F], w[-self.R:], self.flags(a, ck))
        return ('L', ((a,) + ck[1])[:self.F], ck[2], self.flags(a, ck))

    def front(self, k):
        return k[1]

    def flagT(self, k):
        if k[0] == 'L':
            return k[3][0]
        w = k[1]
        T = False
        for i in range(len(w) - 1, -1, -1):
            a = w[i]
            T = (a == ONE and i + 1 < len(w) and w[i + 1] == (1, 0)) or (regular(a) and a[0] in (3, 'B3') and T)
        return T

    def flags(self, a, ck):
        fr = self.front(ck)
        T = (a == ONE and fr[0] == (1, 0)) or (regular(a) and a[0] in (3, 'B3') and self.flagT(ck))
        return (T,)

    def cons(self, a, ck):
        k = self.key_of(a, ck)
        e = (a, ck)
        if e not in self.edges[k]:
            self.edges[k].add(e)
            self.changed.add(k)
        return k


class Abs:
    def __init__(self, g):
        self.g = g
        self.G = collections.defaultdict(set)
        self.ddeps = collections.defaultdict(set)   # node -> G-evals that decomposed it
        self.gdeps = collections.defaultdict(set)   # node -> G-evals that used G(node)
        self.work = collections.deque(); self.inwork = set()
        self.halts = []; self.unc = collections.Counter(); self.unc_ex = {}
        self.cur = None
        self.nev = 0

    # -- helpers used inside an evaluation of G(self.cur)
    def dec(self, k):
        if self.cur is not None:
            self.ddeps[k].add(self.cur)
        return list(self.g.edges[k])

    def need(self, k):
        if self.cur is not None:
            self.gdeps[k].add(self.cur)
        if k not in self.G and k not in self.inwork:
            self.G[k]
            self.inwork.add(k); self.work.append(k)
        return set(self.G[k])

    def push(self, k):
        if k not in self.inwork:
            self.inwork.add(k); self.work.append(k)

    def prepend(self, word, ks):
        out = set(ks)
        for x in reversed(word):
            if x[0] == 'ONES':
                out = self.ones(x[1], x[2], out)
            else:
                out = {self.g.cons(x, k) for k in out}
        return out

    def ones(self, k0, step, ks):
        cur = set(ks)
        for _ in range(k0):
            cur = {self.g.cons(ONE, k) for k in cur}
        if step == 0:
            return cur
        res = set(cur); seen = set()
        while True:
            fk = frozenset(cur)
            if fk in seen:
                break
            seen.add(fk)
            for _ in range(step):
                cur = {self.g.cons(ONE, k) for k in cur}
            res |= cur
        return res

    def fz(self, h, yr):
        """h + y[1:], or h ended at its last token when y[1:] is empty"""
        if yr is None:
            last = h[-1]
            return self.prepend(h[:-1], {self.g.cons((last[0], END), None)})
        return self.prepend(h, {yr})

    def tailed(self, hh, rest):
        if rest is None:
            return self.prepend(hh[:-1], {self.g.cons(hh[-1], None)})
        return self.prepend(hh, {rest})

    def end2(self):
        return self.g.cons((2, END), None)

    def run(self, log=None, every=5000):
        t0 = time.time()
        while self.work:
            k = self.work.popleft(); self.inwork.discard(k)
            self.cur = k
            new = self.evalG(k)
            self.cur = None
            self.nev += 1
            if not new <= self.G[k]:
                self.G[k] |= new
                for p in self.gdeps[k]:
                    self.push(p)
            # nodes whose edges grew: re-evaluate whoever decomposed them
            ch = self.g.changed; self.g.changed = set()
            for n in ch:
                for p in self.ddeps.get(n, ()):
                    self.push(p)
            if log and self.nev % every == 0:
                print('  evals', self.nev, 'G', len(self.G), 'nodes', len(self.g.edges), 'work', len(self.work),
                      'halts', len(self.halts), '%.0fs' % (time.time() - t0), file=log, flush=True)
            if self.halts and os.environ.get('STOPHALT'):
                return 'halt'
        return 'ok'

    def evalG(self, q):
        out = set()
        for a, r in self.dec(q):
            if r is None:
                m = a[0]
                if odd(m):
                    out |= self.prepend([('ONES',) + half_ones(m, 1), (2, 3)], {self.end2()})
                else:
                    out |= self.prepend([('ONES',) + half_ones(m, 0)], {self.end2()})
            elif regular(a):
                for b, y in self.dec(r):
                    out |= self.second(q, a, b, y)
            else:
                out |= self.first(q, a, r)
        return out

    def gg(self, y):
        res = set()
        for g1 in self.need(y):
            res |= self.need(g1)
        return res

    def first(self, q, p, y):
        m, s = p
        out = set()
        if odd(m) and s == 2:
            for g in self.gg(y):
                for a2, rest in self.dec(g):
                    for a3 in add(a2[0], 1):
                        out |= self.tailed([('ONES',) + half_ones(m, 1), (a3, a2[1])], rest)
            return out
        if odd(m) and s == 5:
            for g in self.need(y):
                out |= self.prepend([('ONES',) + half_ones(m, 1), (2, 3)], {g})
            return out
        if not odd(m) and s == 5:
            return self.prepend([('ONES',) + half_ones(m, 2), ONE, (2, 2)], {y})
        for c, yr in self.dec(y):
            cm, s0 = c
            if odd(m) and s == 0:
                h = [('ONES',) + half_ones(m, 1)]
                if cm == 1:
                    out |= self.fz(h + [(1, sh(s0, 2))], yr)
                else:
                    for c1 in add(cm, -1):
                        out |= self.fz(h + [ONE, (c1, s0)], yr)
            elif not odd(m) and s == 3 and c == (1, 0):
                self.halts.append((q, p, y))
            elif not odd(m) and s == 3:
                h = [('ONES',) + half_ones(m, 2)]
                if cm == 1:
                    out |= self.fz(h + [ONE, (3, sh(s0, -1))], yr)
                else:
                    for c1 in add(cm, -1):
                        out |= self.fz(h + [ONE, (3, 0), (c1, s0)], yr)
            elif not odd(m) and s == 2:
                h = [('ONES',) + half_ones(m, 0)]
                if cm == 1:
                    out |= self.fz(h + [(1, sh(s0, 2))], yr)
                else:
                    for c1 in add(cm, -1):
                        out |= self.fz(h + [ONE, (c1, s0)], yr)
            else:
                self.unc[('first', p, c)] += 1; self.unc_ex.setdefault(('first', p, c), q)
        return out

    def second(self, q, a, p, y):
        m, s = p
        out = set()
        pre = ('ONES',) + half_ones(a[0], 1)
        if y is None:
            if s != END:
                self.unc[('second-short', p)] += 1; return out
            for m2 in add(m, 2):
                out |= self.prepend([pre, (m2, 3)], {self.end2()})
            return out
        if s == 3:
            for g in self.need(y):
                for m2 in add(m, 2):
                    out |= self.prepend([pre, (m2, 3)], {g})
            return out
        if s == 0:
            for g in self.gg(y):
                for a2, rest in self.dec(g):
                    for v in add(a2[0], 1, m):
                        out |= self.tailed([pre, (v, a2[1])], rest)
            return out
        for c, yr in self.dec(y):
            cm, s0 = c
            if s == 2 and cm == 1:
                if yr is None:
                    for m2 in add(m, 2):
                        out |= self.prepend([pre, (m2, 3), (2, 3)], {self.end2()})
                else:
                    for g in self.gg(yr):
                        for a2, rest in self.dec(g):
                            for m2 in add(m, 2):
                                for v in add(a2[0], 1):
                                    out |= self.tailed([pre, (m2, 3), (v, a2[1])], rest)
            elif s == 5:
                for m2 in add(m, 2):
                    if cm == 1:
                        out |= self.fz([pre, (m2, 3), (3, sh(s0, -1))], yr)
                    else:
                        for c1 in add(cm, -1):
                            out |= self.fz([pre, (m2, 3), (3, 0), (c1, s0)], yr)
            elif s == 2:
                for m2 in add(m, 2):
                    if cm == 2:
                        out |= self.fz([pre, (m2, 3), (1, sh(s0, 2))], yr)
                    else:
                        for c2 in add(cm, -2):
                            out |= self.fz([pre, (m2, 3), ONE, (c2, s0)], yr)
            else:
                self.unc[('second', p, c)] += 1; self.unc_ex.setdefault(('second', p, c), q)
        return out

    def splits(self, U):
        out = set()

        def drop(q0):
            res, seen, st = set(), {q0}, [q0]
            while st:
                q = st.pop()
                for a, r in self.dec(q):
                    if r is not None and regular(a):
                        for b, r2 in self.dec(r):
                            if regular(b) and r2 is not None:
                                if r2 not in seen:
                                    seen.add(r2); st.append(r2)
                            else:
                                res.add(q)
                    else:
                        res.add(q)
            return res
        out |= drop(U)
        for a, r in self.dec(U):
            if regular(a) and r is not None:
                out |= drop(r)
            else:
                out.add(self.g.cons(ONE, U))
        return out


def word_key(g, w):
    k = None
    for a in reversed(w):
        k = g.cons(a, k)
    return k


def explore(F, R, log=sys.stdout, maxround=10 ** 9):
    g = Graph(F, R); A = Abs(g)
    start = word_key(g, [cls((2, END))])
    reach = {start}
    rnd = 0
    while True:
        for t in reach:
            A.need(t)
        A.run(log=log)
        new = set()
        for t in list(reach):
            for U in list(A.G[t]):
                new |= A.splits(U)
        grown = bool(g.changed)
        rnd += 1
        n0 = len(reach); reach |= new
        print('round', rnd, 'reach', len(reach), 'G', len(A.G), 'nodes', len(g.edges),
              'edges', sum(len(v) for v in g.edges.values()), 'halts', len(A.halts), 'unc', dict(A.unc),
              flush=True, file=log)
        if (len(reach) == n0 and not grown and not A.work) or rnd >= maxround or (A.halts and os.environ.get('STOPHALT')):
            break
    return g, A, reach
