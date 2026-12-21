"""Sound end-zone closure for the rule-102 tail map, sizes as classes (1..4 exact, B0..B3 = mod 4 above 4).

A zone is the last K tokens of a tail (class words), or a whole short tail (exact up to classes).  One round trip
does to a zone z one of: nothing; G(L . z) for a left neighbour L in LEFT (the last one or two tokens of the left
side, the rest of the left side being bulk-like); then the last K tokens are kept.  Doubles inside the left side
apply these twice, which the closure covers.  Whole tails (at most K tokens) are followed exactly by G and both
parities of split.  A halt is reported with the chain of zones that leads to it.

usage: zone.py K [LEFT-SPEC]  ; LEFT-SPEC 'all' (default) or a python file defining allowed(L, z) -> bool
"""
import sys, collections, itertools, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from absint import END, add, odd, regular, half_ones, sh

ONE = (1, 3)
CAP = 30           # longest run of 1s kept explicitly


class Halt(Exception):
    pass


def ones_variants(k0, step, cap):
    if step == 0:
        return [k0]
    return list(range(k0, max(k0, cap) + 1, step)) or [k0]


class GC:
    """G on class words; returns a set of class words.  Words longer than `keep` are cut on the left after each
    law (only the last `keep` tokens of every result are needed, and a cut word is only used as the rest of a
    word, never as its front, except through the left-side interfaces which are enumerated separately)."""

    def __init__(self, cap=CAP):
        self.cap = cap
        self.memo = {}

    def G(self, w):
        r = self.memo.get(w)
        if r is None:
            if len(self.memo) > 400000:
                self.memo.clear()
            r = self.memo[w] = frozenset(self._G(w))
        return r

    def ones(self, sc, minus):
        k0, st = half_ones(sc, minus)
        return [(ONE,) * k for k in ones_variants(k0, st, self.cap)]

    def fz(self, hs, yr):
        out = set()
        for h in hs:
            if not yr:
                out.add(h[:-1] + ((h[-1][0], END),))
            else:
                out.add(h + yr)
        return out

    def _G(self, t):
        out = set()
        if len(t) == 1:
            m = t[0][0]
            if odd(m):
                for o in self.ones(m, 1):
                    out.add(o + ((2, 3), (2, END)))
            else:
                for o in self.ones(m, 0):
                    out.add(o + ((2, END),))
            return out
        a = t[0]
        if regular(a):
            p, y = t[1], t[2:]
            m, s = p
            pres = self.ones(a[0], 1)
            if not y:
                if s != END:
                    raise ValueError('second short ' + str(t))
                return {pre + ((m2, 3), (2, END)) for pre in pres for m2 in add(m, 2)}
            c, s0 = y[0]; yr = y[1:]
            if s == 3:
                return {pre + ((m2, 3),) + g for pre in pres for m2 in add(m, 2) for g in self.G(y)}
            if s == 0:
                for g1 in self.G(y):
                    for gg in self.G(g1):
                        for v in add(gg[0][0], 1, m):
                            for pre in pres:
                                out.add(pre + ((v, gg[0][1]),) + gg[1:])
                return out
            if s == 2 and y[0] in ((1, 3), (1, END)):
                if not yr:
                    return {pre + ((m2, 3), (2, 3), (2, END)) for pre in pres for m2 in add(m, 2)}
                for g1 in self.G(yr):
                    for gg in self.G(g1):
                        for v in add(gg[0][0], 1):
                            for m2 in add(m, 2):
                                for pre in pres:
                                    out.add(pre + ((m2, 3), (v, gg[0][1])) + gg[1:])
                return out
            if s == 5:
                hs = set()
                for pre in pres:
                    for m2 in add(m, 2):
                        if c == 1:
                            hs.add(pre + ((m2, 3), (3, sh(s0, -1))))
                        else:
                            for c1 in add(c, -1):
                                hs.add(pre + ((m2, 3), (3, 0), (c1, s0)))
                return self.fz(hs, yr)
            if s == 2 and c != 1:
                hs = set()
                for pre in pres:
                    for m2 in add(m, 2):
                        if c == 2:
                            hs.add(pre + ((m2, 3), (1, sh(s0, 2))))
                        else:
                            for c2 in add(c, -2):
                                hs.add(pre + ((m2, 3), ONE, (c2, s0)))
                return self.fz(hs, yr)
            raise ValueError('uncovered second ' + str(t[:3]))
        m, s = a
        y = t[1:]
        c, s0 = y[0]; yr = y[1:]
        if odd(m) and s == 0:
            hs = set()
            for o in self.ones(m, 1):
                if c == 1:
                    hs.add(o + ((1, sh(s0, 2)),))
                else:
                    for c1 in add(c, -1):
                        hs.add(o + (ONE, (c1, s0)))
            return self.fz(hs, yr)
        if odd(m) and s == 2:
            for g1 in self.G(y):
                for gg in self.G(g1):
                    for v in add(gg[0][0], 1):
                        for o in self.ones(m, 1):
                            out.add(o + ((v, gg[0][1]),) + gg[1:])
            return out
        if odd(m) and s == 5:
            return {o + ((2, 3),) + g for o in self.ones(m, 1) for g in self.G(y)}
        if not odd(m) and s == 3 and y[0] == (1, 0):
            raise Halt(t)
        if not odd(m) and s == 3:
            hs = set()
            for o in self.ones(m, 2):
                if c == 1:
                    hs.add(o + (ONE, (3, sh(s0, -1))))
                else:
                    for c1 in add(c, -1):
                        hs.add(o + (ONE, (3, 0), (c1, s0)))
            return self.fz(hs, yr)
        if not odd(m) and s == 2:
            hs = set()
            for o in self.ones(m, 0):
                if c == 1:
                    hs.add(o + ((1, sh(s0, 2)),))
                else:
                    for c1 in add(c, -1):
                        hs.add(o + (ONE, (c1, s0)))
            return self.fz(hs, yr)
        if not odd(m) and s == 5:
            return {o + (ONE, (2, 2)) + y for o in self.ones(m, 2)}
        if t == ((2, 0), (1, END)):
            return {((2, 3), (2, 3), (2, END))}
        raise ValueError('uncovered first ' + str(t[:2]))


def split(U, y):
    U = list(U); i = 0
    if y == 1:
        if len(U) > 1 and regular(U[0]):
            i = 1
        else:
            U = [ONE] + U
    while i + 1 < len(U) and regular(U[i]) and regular(U[i + 1]):
        i += 2
    return tuple(U[i:])


def main():
    K = int(sys.argv[1])
    allowed = None
    if len(sys.argv) > 2 and sys.argv[2] != 'all':
        ns = {}
        exec(open(sys.argv[2]).read(), ns)
        allowed = ns['allowed']
    maxz = int(os.environ.get('MAXZ', '2000000'))
    g = GC(cap=int(os.environ.get("CAP", 2 * K + 6)))
    # alphabet of left tokens: every class token seen so far in zones (grows)
    alpha = {(sc, gp) for sc in (1, 2, 3, 4, 'B0', 'B1', 'B2', 'B3') for gp in (0, 2, 3, 5)}
    start = ('full', ((2, END),))
    par = {start: None}
    q = collections.deque([start])
    halts = []
    unc = collections.Counter()
    t0 = time.time()

    def add_state(st, frm):
        if st not in par:
            par[st] = frm
            q.append(st)
            for x in st[1]:
                if x[1] != END and x not in alpha:
                    print('new token', x, flush=True); alpha.add(x)

    def chain(st):
        out = []
        while st is not None:
            out.append(st)
            st = par[st][0] if par[st] else None
        return out
    n = 0
    while q and len(par) < maxz:
        st = q.popleft(); n += 1
        kind, z = st
        if kind == 'full':
            try:
                Us = g.G(z)
            except Halt as h:
                halts.append((st, 'G', h.args[0])); continue
            except ValueError as e:
                unc[str(e)[:60]] += 1; continue
            for U in Us:
                for y in (0, 1):
                    w = split(U, y)
                    ns = ('full', w) if len(w) <= K else ('zone', w[-K:])
                    add_state(ns, (st, 'split%d' % y))
            continue
        # a zone: every left neighbour L
        lefts = [()] + [(x,) for x in alpha] + [(a, x) for a in alpha if regular(a) for x in alpha]
        add_state(st, None)
        for L in lefts:
            if allowed is not None and L and not allowed(L, z):
                continue
            w = L + z
            if L and len(L) == 1 and regular(L[0]):
                pass     # (a, z0) is a pair: fine
            try:
                Us = g.G(w)
            except Halt as h:
                halts.append((st, L, h.args[0]))
                if len(halts) <= 5:
                    print('HALT  left', L, ' zone', z, ' at', h.args[0], flush=True)
                    for c in chain(st)[:12]:
                        print('    <-', c, par[c][1] if par[c] else '', flush=True)
                continue
            except ValueError as e:
                unc[str(e)[:60]] += 1; continue
            for U in Us:
                if len(U) >= K:
                    add_state(('zone', U[-K:]), (st, L))
        if n % 2000 == 0:
            print('states', len(par), 'queue', len(q), 'halts', len(halts), 'alpha', len(alpha),
                  '%.0fs' % (time.time() - t0), flush=True)
    print('DONE states', len(par), 'queue', len(q), 'halts', len(halts), 'unc', dict(unc))
    hl = collections.Counter(str(h[1]) for h in halts)
    print('halts by left neighbour', hl.most_common(20))


if __name__ == '__main__':
    main()
