"""Sea abstraction of the rule-102 tails.

Words over class tokens (sizes 1..4 exact, B0..B3 mod 4 above) and the token 'S' = any sequence (possibly empty) of
regular odd groups (the sea).  Regular odd groups farther than T tokens from every particle (any non-regular token,
END included) are merged into S.  G is evaluated by the laws (lawcheck.py) with S decomposed as needed:
  G(S y)   = G(y)  |  S G(y)  |  S G(r y) for every odd class r     (S consumed in pairs, even or odd length)
  c . rest for a word starting with S: S empty, or c = r (any odd class) and rest = S . (rest of the word)
Every result is normalised, which only enlarges the set (sound).  BFS over tails with both parities of split; a halt
is an even group (gap 3) in a first slot followed by 1_0.

usage: sea.py T [MAXSTATES]
"""
import sys, os, collections, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from absintx import EX, END, add, odd, regular as reg0, half_ones, sh

S = 'S'
X = 'X'
P = int(os.environ.get('P', '99'))
LEFTS = None
ONE = (1, 3)
ODD = tuple(range(1, EX + 1, 2)) + ('B1', 'B3')
LEFT1 = [(sc, 3) for sc in tuple(range(1, EX + 1)) + ('B0', 'B1', 'B2', 'B3')] + [(3, 0), (3, 2)]


REGSET = frozenset((sc, 3) for sc in ODD)


def regular(x):
    return x in REGSET


class Halt(Exception):
    pass


class Sea:
    def __init__(self, T):
        self.T = T
        self.memo = {}
        self.unc = collections.Counter()
        self.deps = collections.defaultdict(set)
        self.work = collections.deque(); self.inwork = set(); self.cur = None; self.halts = []

    def lite(self, w):
        out = []
        for x in w:
            if x == S and out and out[-1] == S:
                continue
            out.append(x)
        return tuple(out)

    def norm(self, w):
        w = self.norm0(w)
        part = [i for i, x in enumerate(w) if x not in (S, X) and not regular(x)]
        if len(part) > P:
            cut = part[-P] - self.T
            if cut > 0:
                w = (X,) + tuple(x for x in w[cut:])
                w = self.norm0(w)
        return w

    def norm0(self, w):
        if X in w:
            w = w[len(w) - 1 - w[::-1].index(X):]
        T = self.T
        n = len(w)
        keep = bytearray(n)
        KE = int(os.environ.get('KE', '0'))
        for j in range(max(0, n - KE), n):
            keep[j] = 1
        KF = getattr(self, 'kfnow', int(os.environ.get('KF', '0')))
        for j in range(min(KF, n)):
            if w[j] == X:
                break
            keep[j] = 1
        for i, x in enumerate(w):
            if x in ((3, 0), (3, 2)) and i > 0:
                keep[i - 1] = 1
        for i, x in enumerate(w):
            if x not in REGSET and x != S and x != X:
                lo = i - T if i > T else 0
                hi = i + T + 1 if i + T + 1 < n else n
                for j in range(lo, hi):
                    keep[j] = 1
        out = []
        prevS = False
        for i, x in enumerate(w):
            if x == S or (x in REGSET and not keep[i]):
                if not prevS:
                    out.append(S); prevS = True
            else:
                out.append(x); prevS = False
        return tuple(out)

    def gram(self, L, y):
        """interior grammar at the junction: 3_0 is followed by an even group, 3_2 by an odd one"""
        if os.environ.get('NOGRAM'):
            return True
        for c, _ in self.heads(y):
            if c == X:
                return True
            if L == (3, 0) and not (c[1] in (3, END) and not odd(c[0])):
                continue
            if L == (3, 2) and not (c[1] in (3, END) and odd(c[0])):
                continue
            return True
        return False

    def heads(self, y):
        """(c, rest) for the words of y"""
        if not y:
            return []
        if y[0] == X:
            return [(X, y)]
        if y[0] != S:
            return [(y[0], y[1:])]
        out = [((r, 3), y) for r in ODD]           # S is nonempty: one token r, then S again or not
        out += [((r, 3), y[1:]) for r in ODD]
        return out

    def ones(self, sc, minus):
        k0, st = half_ones(sc, minus)
        if st == 0:
            return [(ONE,) * k0]
        cap = k0 + 2 * (self.T + 1)
        return [(ONE,) * k for k in range(k0, cap + 1, 2)] + [(S,)]

    def G(self, w):
        """current approximation of G(w); schedules w and records the dependency of the running evaluation"""
        if self.cur is not None:
            self.deps[w].add(self.cur)
        r = self.memo.get(w)
        if r is None:
            r = self.memo[w] = frozenset()
            self.work.append(w); self.inwork.add(w)
        return r

    def solve(self):
        nev = 0; t0 = time.time()
        while self.work:
            nev += 1
            if nev % 20000 == 0:
                bw = max(self.memo, key=lambda k: len(self.memo[k])); big = self.memo[bw]
                print('   biggest: G(', ' '.join(map(fmt, bw)), ')  e.g.', [' '.join(map(fmt, x)) for x in list(big)[:3]])
                print('   evals', nev, 'memo', len(self.memo), 'work', len(self.work), 'largest set', len(big),
                      'longest word', max(map(len, self.memo)), '%.0fs' % (time.time() - t0), flush=True)
            w = self.work.popleft(); self.inwork.discard(w)
            prev = self.cur; self.cur = w
            try:
                self.kfnow = int(os.environ.get('KFM', '0'))
                new = frozenset((self.lite(x) if os.environ.get('NONORM') else self.norm(x)) for x in self._G(w))
                self.kfnow = int(os.environ.get('KF', '0'))
            except Halt as h:
                self.halts.append((w, h.args[0])); new = frozenset()
            except ValueError as e:
                self.unc[str(e)] += 1; new = frozenset()
            self.cur = prev
            if not new <= self.memo[w]:
                self.memo[w] = self.memo[w] | new
                for d in self.deps[w]:
                    if d not in self.inwork:
                        self.inwork.add(d); self.work.append(d)

    def fz(self, hs, yr):
        out = set()
        for h in hs:
            if not yr:
                if h[-1] == S:
                    raise ValueError('S ends a freeze head')
                out.add(h[:-1] + ((h[-1][0], END),))
            else:
                out.add(h + yr)
        return out

    def _G(self, t):
        out = set()
        if t[0] == X:                       # any left part: it leaves y alone, sweeps it, or ends next to it
            y = t[1:]
            if y:
                out.add(t)
                for g in self.G(y):
                    out.add((X,) + g)
                for L in LEFT1:
                    if not self.gram(L, y):
                        continue
                    for g in self.G((L,) + y):
                        out.add((X,) + g)
                    if L in ((3, 0), (3, 2)) or L[0] == 1 or os.environ.get('ALLPAIRS'):
                        for a in ODD:
                            for g in self.G(((a, 3), L) + y):
                                out.add((X,) + g)
            return out
        if t[0] == S:
            y = t[1:]
            for g in self.G(y):
                out.add((S,) + g)
            for r in ODD:
                for g in self.G(((r, 3),) + y):
                    out.add(g)
            for r in ODD:
                for g in self.G(((r, 3),) + y):
                    out.add((S,) + g)
            return out
        if len(t) == 1:
            m = t[0][0]
            if odd(m):
                return {o + ((2, 3), (2, END)) for o in self.ones(m, 1)}
            return {o + ((2, END),) for o in self.ones(m, 0)}
        a = t[0]
        if regular(a):
            if t[1] == S:
                for g in self.G(t[2:]) if t[2:] else []:
                    out.add((S,) + g)
                for g in self.G(t[1:]):
                    out.add((S,) + g)
                if not t[2:]:
                    raise ValueError('a S at the end')
                return out
            p, y = t[1], t[2:]
            m, s = p
            pres = self.ones(a[0], 1)
            if not y:
                if s != END:
                    raise ValueError('second short')
                return {pre + ((m2, 3), (2, END)) for pre in pres for m2 in add(m, 2)}
            if s == 3:
                return {pre + ((m2, 3),) + g for pre in pres for m2 in add(m, 2) for g in self.G(y)}
            if s == 0:
                for g1 in self.G(y):
                    for g in self.G(g1):
                        if g[0] == X:
                            out.add(g); continue
                        for c, rest in self.heads(g):
                            for v in add(c[0], 1, m):
                                for pre in pres:
                                    out.add(pre + ((v, c[1]),) + rest)
                return out
            for c, yr in self.heads(y):
                cm, s0 = c
                if s == 2 and c in ((1, 3), (1, END)):
                    if not yr:
                        out |= {pre + ((m2, 3), (2, 3), (2, END)) for pre in pres for m2 in add(m, 2)}
                        continue
                    for g1 in self.G(yr):
                        for g in self.G(g1):
                            if g[0] == X:
                                out.add(g); continue
                            for c2, rest in self.heads(g):
                                for v in add(c2[0], 1):
                                    for m2 in add(m, 2):
                                        for pre in pres:
                                            out.add(pre + ((m2, 3), (v, c2[1])) + rest)
                elif s == 5:
                    hs = set()
                    for pre in pres:
                        for m2 in add(m, 2):
                            if cm == 1:
                                hs.add(pre + ((m2, 3), (3, sh(s0, -1))))
                            else:
                                for c1 in add(cm, -1):
                                    hs.add(pre + ((m2, 3), (3, 0), (c1, s0)))
                    out |= self.fz(hs, yr)
                elif s == 2 and cm != 1:
                    hs = set()
                    for pre in pres:
                        for m2 in add(m, 2):
                            if cm == 2:
                                hs.add(pre + ((m2, 3), (1, sh(s0, 2))))
                            else:
                                for c2 in add(cm, -2):
                                    hs.add(pre + ((m2, 3), ONE, (c2, s0)))
                    out |= self.fz(hs, yr)
                else:
                    self.unc[('second', p, c)] += 1
            return out
        m, s = a
        y = t[1:]
        if odd(m) and s == 2:
            for g1 in self.G(y):
                for g in self.G(g1):
                    if g[0] == X:
                        out.add(g); continue
                    for c, rest in self.heads(g):
                        for v in add(c[0], 1):
                            for o in self.ones(m, 1):
                                out.add(o + ((v, c[1]),) + rest)
            return out
        if odd(m) and s == 5:
            return {o + ((2, 3),) + g for o in self.ones(m, 1) for g in self.G(y)}
        if not odd(m) and s == 5:
            return {o + (ONE, (2, 2)) + y for o in self.ones(m, 2)}
        for c, yr in self.heads(y):
            cm, s0 = c
            if odd(m) and s == 0:
                hs = set()
                for o in self.ones(m, 1):
                    if cm == 1:
                        hs.add(o + ((1, sh(s0, 2)),))
                    else:
                        for c1 in add(cm, -1):
                            hs.add(o + (ONE, (c1, s0)))
                out |= self.fz(hs, yr)
            elif not odd(m) and s == 3 and c == (1, 0):
                raise Halt(t)
            elif not odd(m) and s == 3:
                hs = set()
                for o in self.ones(m, 2):
                    if cm == 1:
                        hs.add(o + (ONE, (3, sh(s0, -1))))
                    else:
                        for c1 in add(cm, -1):
                            hs.add(o + (ONE, (3, 0), (c1, s0)))
                out |= self.fz(hs, yr)
            elif not odd(m) and s == 2:
                hs = set()
                for o in self.ones(m, 0):
                    if cm == 1:
                        hs.add(o + ((1, sh(s0, 2)),))
                    else:
                        for c1 in add(cm, -1):
                            hs.add(o + (ONE, (c1, s0)))
                out |= self.fz(hs, yr)
            elif (a, c) == ((2, 0), (1, END)):
                out.add(((2, 3), (2, 3), (2, END)))
            else:
                self.unc[('first', a, c)] += 1
        return out

    def split(self, U, y):
        """abstract split(U, y)"""
        if U and U[0] == X:
            return {U}
        res = set()
        if y == 1:
            starts = []
            for c, rest in self.heads(U):
                if regular(c) and rest:
                    starts.append(rest)
                else:
                    starts.append((ONE,) + U)
        else:
            starts = [U]
        for w in starts:
            seen = set(); st = [w]
            while st:
                v = st.pop()
                if v in seen:
                    continue
                seen.add(v)
                res.add(v)        # stopping here is allowed only if the front is not a pair, refined below
                for c, rest in self.heads(v):
                    if regular(c):
                        for c2, rest2 in self.heads(rest):
                            if regular(c2) and rest2:
                                st.append(rest2)
        # keep only words whose front is not a pair of regular groups (S at the front may be empty)
        out = set()
        for v in res:
            hs = self.heads(v)
            if v and v[0] == S:
                for r in ODD:
                    u = ((r, 3),) + v[1:]
                    if not (len(u) > 1 and regular(u[1])):
                        out.add(u)
                continue
            if len(v) > 1 and regular(v[0]) and v[1] != S and regular(v[1]):
                continue
            out.add(v)
        return {self.norm(v) for v in out}


def main():
    T = int(sys.argv[1]); maxs = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 6
    sea = Sea(T)
    start = ((2, END),)
    reach = {start: None}
    t0 = time.time(); rnd = 0
    while True:
        for t in reach:
            sea.G(t)
        sea.solve()
        new = {}
        for t in reach:
            for U in sea.memo[t]:
                for y in (0, 1):
                    for w in sea.split(U, y):
                        if w not in reach and w not in new:
                            new[w] = t
        rnd += 1
        print('round', rnd, 'tails', len(reach), 'new', len(new), 'G words', len(sea.memo), 'halts', len(sea.halts),
              'maxlen', max(map(len, reach)), 'unc', dict(sea.unc), '%.0fs' % (time.time() - t0), flush=True)
        if sea.halts:
            for w, at in sea.halts[:4]:
                print('HALT  G(', ' '.join(map(fmt, w)), ') at', ' '.join(map(fmt, at)))
            break
        if not new or len(reach) > maxs or rnd >= int(os.environ.get('MAXROUND', 10 ** 9)):
            break
        reach.update(new)
    print('END tails', len(reach), 'halts', len(sea.halts))
    import pickle
    pickle.dump(reach, open(os.environ.get('OUT', 'sea_reach.pkl'), 'wb'))


def fmt(x):
    if x in (S, X):
        return x
    m, s = x
    return f'{m}' if s == 3 else (f'{m}$' if s == END else f'{m}_{s}')


if __name__ == '__main__':
    main()
