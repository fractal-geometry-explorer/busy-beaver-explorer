"""Sound abstract interpretation of the tail map G under every parity input (rule-102 machines, right end).

Abstraction: a right-to-left deterministic automaton D on token classes.  A word w is abstracted by D(w).  G is
abstracted by the least fixpoint of the recursive laws (endlaws.py, plus the law for a short gap in a second slot
followed by a single 1), evaluated on the productions D(a w) = delta(D(w), a).  Over-approximation enters only
through D merging words.  Reports halts (an even group in a first slot followed by 1_0), law gaps, and the size of
the fixpoint.

Size classes: 1, 2, 3, 4 exact; 'B0' (8, 12, ..), 'B1' (5, 9, ..), 'B2' (6, 10, ..), 'B3' (7, 11, ..).
A class token is (size class, gap); gap END = -1 marks the last group.

D state: ('W', word) for words of at most F + R tokens, else ('L', front F tokens, end R tokens, flags).
"""
import sys, collections, itertools, pickle, os, time

END = -1
BIG = ('B0', 'B1', 'B2', 'B3')
EX = int(os.environ.get('EX', '4'))
BMIN = {('B%d' % r): min(n for n in range(EX + 1, EX + 5) if n % 4 == r) for r in range(4)}


def scls(n):
    if n <= 0:
        raise ValueError(n)
    return n if n <= EX else 'B%d' % (n % 4)


def reps(sc):
    return (sc,) if isinstance(sc, int) else (BMIN[sc], BMIN[sc] + 4)


def add(sc, d, sc2=None):
    """classes of x + d (+ y): set"""
    out = set()
    xs = reps(sc)
    ys = reps(sc2) if sc2 is not None else (0,)
    for x in xs:
        for y in ys:
            v = x + y + d
            if v >= 1:
                out.add(scls(v))
    return out


def odd(sc):
    return reps(sc)[0] % 2 == 1


def regular(t):
    return t[1] == 3 and odd(t[0])


def cls(tok):
    m, s = tok
    return (scls(m), s)


def half_ones(sc, minus):
    """the counts k = (m - minus) / 2 for m in class sc: (k0, step) with step 0 (exact) or 2"""
    if isinstance(sc, int):
        return ((sc - minus) // 2, 0)
    return ((BMIN[sc] - minus) // 2, 2)


def sh(s, d):
    return s if s == END else s + d


# ------------------------------------------------------------------ the automaton D
class D:
    def __init__(self, F, R, bigrams, flags=('T',)):
        self.F, self.R, self.bg, self.flags = F, R, bigrams, flags
        self.alpha = sorted({a for a, b in bigrams} | {b for a, b in bigrams}, key=str)
        self.junk = set()          # bigrams seen outside the grammar

    def flagvals(self, a, q):
        """flags of a.w from a and the state q of w"""
        f = q[3] if q[0] == 'L' else self.flags_word(q[1])
        front = q[2][:0] if False else self.front(q)
        T = (a == (1, 3) and len(front) > 0 and front[0] == (1, 0)) or \
            (regular(a) and a[0] in (3, 'B3') and f[0])
        return (T,)

    def flags_word(self, w):
        T = False
        for i in range(len(w) - 1, -1, -1):
            a = w[i]
            T = (a == (1, 3) and i + 1 < len(w) and w[i + 1] == (1, 0)) or (regular(a) and a[0] in (3, 'B3') and T)
        return (T,)

    def front(self, q):
        return q[1] if q[0] == 'W' else q[1]

    def word_state(self, w):
        w = tuple(w)
        if len(w) <= self.F + self.R:
            return ('W', w)
        return ('L', w[:self.F], w[-self.R:], self.flags_word(w))

    def delta(self, q, a):
        """state of a.w; None if a bigram is outside the grammar"""
        fr = self.front(q)
        if fr and (a, fr[0]) not in self.bg:
            self.junk.add((a, fr[0]))
        if q[0] == 'W':
            return self.word_state((a,) + q[1])
        return ('L', ((a,) + q[1])[:self.F], q[2], self.flagvals(a, q))

    def first(self, q):
        return self.front(q)[0]

    def preds(self, q):
        """all (a, q') with delta(q', a) == q and q' nonempty"""
        if q[0] == 'W':
            w = q[1]
            if len(w) <= 1:
                return []
            return [(w[0], ('W', w[1:]))]
        front, end, fl = q[1], q[2], q[3]
        a = front[0]
        out = []
        # q' = W of length F + R: front[1:] + (u,) + end ; or q' = L(front[1:] + (u,), end, flags')
        cands = [u for u in self.alpha if (front[-1], u) in self.bg] if self.F > 1 else self.alpha
        for u in cands:
            w = front[1:] + (u,) + end
            if self.F > 1 and (u, end[0]) in self.bg or self.F == 1:
                q1 = ('W', w) if len(w) <= self.F + self.R else None
                if q1 is not None and self.delta(q1, a) == q:
                    out.append((a, q1))
            for f in itertools.product((False, True), repeat=len(fl)):
                q1 = ('L', front[1:] + (u,), end, f)
                if self.delta(q1, a) == q:
                    out.append((a, q1))
        return out


# ------------------------------------------------------------------ abstract G
class Abs:
    def __init__(self, d):
        self.d = d
        self.G = collections.defaultdict(set)   # state -> set of states of G(w)
        self.deps = collections.defaultdict(set)  # state -> states whose G uses G(state)
        self.work = collections.deque()
        self.inwork = set()
        self.halts = []
        self.uncovered = collections.Counter()
        self.unc_ex = {}
        self._preds = {}

    def preds(self, q):
        r = self._preds.get(q)
        if r is None:
            r = self._preds[q] = self.d.preds(q)
        return r

    def need(self, q, by):
        """G(q) is used by `by`"""
        if by is not None:
            self.deps[q].add(by)
        if q not in self.G and q not in self.inwork:
            self.G[q]
            self.inwork.add(q)
            self.work.append(q)
        return self.G[q]

    def prepend(self, word, states):
        """states of word . w for w in states; word is a list of class tokens or ('ONES', k0, step)"""
        out = set(states)
        for x in reversed(word):
            if isinstance(x, tuple) and x and x[0] == 'ONES':
                out = self.ones(x[1], x[2], out)
            else:
                out = {self.d.delta(q, x) for q in out}
        return out

    def ones(self, k0, step, states):
        cur = set(states)
        for _ in range(k0):
            cur = {self.d.delta(q, (1, 3)) for q in cur}
        if step == 0:
            return cur
        res = set(cur)
        seen = set()
        while True:
            key = frozenset(cur)
            if key in seen:
                break
            seen.add(key)
            for _ in range(step):
                cur = {self.d.delta(q, (1, 3)) for q in cur}
            res |= cur
        return res

    def decomp(self, q):
        """(first token, state of the rest or None if q is one token)"""
        if q[0] == 'W' and len(q[1]) == 1:
            return [(q[1][0], None)]
        return self.preds(q)

    def endword(self, h):
        """h is the whole output: its last token ends the tape"""
        return h

    def run(self, maxstates=10 ** 6, log=None):
        t0 = time.time()
        while self.work:
            q = self.work.popleft()
            self.inwork.discard(q)
            new = self.evalG(q)
            if not new <= self.G[q]:
                self.G[q] |= new
                for p in self.deps[q]:
                    if p not in self.inwork:
                        self.inwork.add(p)
                        self.work.append(p)
            if len(self.G) > maxstates:
                return 'too many states'
            self.nev = getattr(self, 'nev', 0) + 1
            if self.nev > int(os.environ.get('MAXEV', 10**12)):
                raise SystemExit('MAXEV')
            if log and self.nev % 2000 == 0:
                print('  G states', len(self.G), 'work', len(self.work), 'halts', len(self.halts),
                      'unc', sum(self.uncovered.values()), '%.0fs' % (time.time() - t0), file=log, flush=True)
        return 'ok'

    def unc(self, key, q):
        self.uncovered[key] += 1
        self.unc_ex.setdefault(key, q)

    def evalG(self, q):
        out = set()
        for a, r in self.decomp(q):
            if r is None:                                    # a single (last) group a = m$
                m = a[0]
                if odd(m):
                    out |= self.prepend([('ONES',) + half_ones(m, 1), (2, 3)], {('W', ((2, END),))})
                else:
                    out |= self.prepend([('ONES',) + half_ones(m, 0)], {('W', ((2, END),))})
                continue
            if regular(a):                                   # second slot: p = a b
                for b, y in self.decomp(r):
                    out |= self.second(q, a, b, y)
            else:
                out |= self.first(q, a, r)
        return out

    def freeze_out(self, h, yrest):
        """h + y[1:], or h with its last token ending the tape when y[1:] is empty"""
        if yrest is None:
            last = h[-1]
            return self.prepend(h[:-1] + [(last[0], END)], {None}) if False else \
                self.prepend(h[:-1], {('W', ((last[0], END),))})
        return self.prepend(h, {yrest})

    def first(self, q, p, y):
        m, s = p
        out = set()
        for c, yr in self.decomp(y):
            cm, s0 = c
            if odd(m) and s == 0:
                h = [('ONES',) + half_ones(m, 1)]
                if cm == 1:
                    h += [(1, sh(s0, 2))]
                    out |= self.freeze_out(h, yr)
                else:
                    for c1 in add(cm, -1):
                        out |= self.freeze_out(h + [(1, 3), (c1, s0)], yr)
            elif odd(m) and s == 2:
                gg = set()
                for g1 in self.need(y, q):
                    gg |= self.need(g1, q)
                for g in gg:
                    for a2, rest in self.decomp(g):
                        for a3 in add(a2[0], 1):
                            hh = [('ONES',) + half_ones(m, 1), (a3, a2[1])]
                            out |= self.prepend(hh, {rest}) if rest is not None else self.prepend(hh[:-1], {('W', (hh[-1],))})
            elif odd(m) and s == 5:
                for g in self.need(y, q):
                    out |= self.prepend([('ONES',) + half_ones(m, 1), (2, 3)], {g})
            elif not odd(m) and s == 3 and c == (1, 0):
                self.halts.append((q, p, c))
            elif not odd(m) and s == 3:
                h = [('ONES',) + half_ones(m, 2)]
                if cm == 1:
                    out |= self.freeze_out(h + [(1, 3), (3, sh(s0, -1))], yr)
                else:
                    for c1 in add(cm, -1):
                        out |= self.freeze_out(h + [(1, 3), (3, 0), (c1, s0)], yr)
            elif not odd(m) and s == 2:
                h = [('ONES',) + half_ones(m, 0)]
                if cm == 1:
                    out |= self.freeze_out(h + [(1, sh(s0, 2))], yr)
                else:
                    for c1 in add(cm, -1):
                        out |= self.freeze_out(h + [(1, 3), (c1, s0)], yr)
            elif not odd(m) and s == 5:
                out |= self.prepend([('ONES',) + half_ones(m, 2), (1, 3), (2, 2)], {y})
            else:
                self.unc(('first', p, c), q)
        return out

    def second(self, q, a, p, y):
        m, s = p
        out = set()
        pre = ('ONES',) + half_ones(a[0], 1)
        if y is None:                                        # a m$: pre, m + 2, 2$
            if s != END:
                self.unc(('second-short', a, p), q)
                return out
            for m2 in add(m, 2):
                out |= self.prepend([pre, (m2, 3)], {('W', ((2, END),))})
            return out
        for c, yr in self.decomp(y):
            cm, s0 = c
            if s == 3:
                for g in self.need(y, q):
                    for m2 in add(m, 2):
                        out |= self.prepend([pre, (m2, 3)], {g})
            elif s == 0 or (s == 2 and cm == 1):
                gg = set()
                for g1 in self.need(y if s == 0 else yr, q) if (s == 0 or yr is not None) else ():
                    gg |= self.need(g1, q)
                if s == 2 and yr is None:              # a m_2 1$: pre, m + 2, 2, 2$
                    for m2 in add(m, 2):
                        out |= self.prepend([pre, (m2, 3), (2, 3)], {('W', ((2, END),))})
                for g in gg:
                    for a2, rest in self.decomp(g):
                        if s == 0:
                            heads = [[(v, a2[1])] for v in add(a2[0], 1, m)]
                        else:
                            heads = [[(m2, 3), (v, a2[1])] for m2 in add(m, 2) for v in add(a2[0], 1)]
                        for hh in heads:
                            hh = [pre] + hh
                            out |= self.prepend(hh, {rest}) if rest is not None else \
                                self.prepend(hh[:-1], {('W', (hh[-1],))})
            elif s == 5:
                for m2 in add(m, 2):
                    if cm == 1:
                        out |= self.freeze_out([pre, (m2, 3), (3, sh(s0, -1))], yr)
                    else:
                        for c1 in add(cm, -1):
                            out |= self.freeze_out([pre, (m2, 3), (3, 0), (c1, s0)], yr)
            elif s == 2:
                for m2 in add(m, 2):
                    if cm == 2:
                        out |= self.freeze_out([pre, (m2, 3), (1, sh(s0, 2))], yr)
                    else:
                        for c2 in add(cm, -2):
                            out |= self.freeze_out([pre, (m2, 3), (1, 3), (c2, s0)], yr)
            else:
                self.unc(('second', a, p, c), q)
        return out


def splits(A, U):
    """abstract split(U, y) for y = 0, 1"""
    d = A.d
    out = set()

    def drop(q0):
        res, seen, st = set(), {q0}, [q0]
        while st:
            q = st.pop()
            for a, r in A.decomp(q):
                if r is not None and regular(a):
                    for b, r2 in A.decomp(r):
                        if regular(b) and r2 is not None:
                            if r2 not in seen:
                                seen.add(r2); st.append(r2)
                        else:
                            res.add(q)
                else:
                    res.add(q)
        return res
    out |= drop(U)
    for a, r in A.decomp(U):
        if regular(a) and r is not None:
            out |= drop(r)
        else:
            out.add(d.delta(U, (1, 3)))
    return out
