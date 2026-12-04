"""Nested run-length simulator (motifs of runs).

Tape = two stacks of items (w, n); w is a word id. Word 0/1 = single cells; other ids = tuples of items
(left-to-right). Head sits between stacks, state q, facing d (+1 reads top of R, -1 top of L).
Crossing a compound word is computed by simulating its items alone, memoized by (q, d, w).
"""
import sys
sys.setrecursionlimit(10000)

def parse(tm):
    T = {}
    for i, p in enumerate(tm.split('_')):
        for s in range(2):
            t = p[3*s:3*s+3]
            T[(i, s)] = None if t[2] in '-Z' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return T

class Halt(Exception):
    pass

class Nest:
    def __init__(self, tm, kmax=8, maxcross=200000):
        self.T = parse(tm)
        self.words = [None, None]      # id -> tuple of items
        self.wid = {}
        self.wlen = [1, 1]             # cells per word
        self.L = []; self.R = []
        self.q = 0; self.d = 1
        self.steps = 0
        self.kmax = kmax
        self.memo = {}
        self.maxcross = maxcross
        self.nmacro = 0
        self.halted = None; self.nonhalt = None

    def intern(self, items):
        items = tuple(items)
        w = self.wid.get(items)
        if w is None:
            w = len(self.words)
            self.words.append(items)
            self.wid[items] = w
            self.wlen.append(sum(self.wlen[a] * b for a, b in items))
        return w

    # ---- stack helpers ----
    @staticmethod
    def push_raw(S, w, n):
        if n <= 0: return
        if S and S[-1][0] == w:
            S[-1] = (w, S[-1][1] + n)
        else:
            S.append((w, n))

    def push(self, S, w, n, isL):
        self.push_raw(S, w, n)
        self.fold(S, isL)

    def fold(self, S, isL, symbolic=False):
        # absorb / new fold, repeated until nothing changes
        changed = True
        while changed:
            changed = False
            ls = len(S)
            for k in range(1, self.kmax + 1):
                if ls < k + 1: break
                # absorb: S[-k-1] is compound (W,c) with W == top k items
                W, c = S[-k-1]
                if W > 1:
                    top = S[-k:]
                    items = tuple(top) if isL else tuple(reversed(top))
                    if self.words[W] == items:
                        del S[-k:]
                        S[-1] = (W, c + 1)
                        changed = True
                        break
                if ls >= 2 * k and k >= 2 and S[-k:] == S[-2*k:-k] and (not symbolic or all(isinstance(b, int) for a, b in S[-k:])):
                    top = S[-k:]
                    items = tuple(top) if isL else tuple(reversed(top))
                    w = self.intern(items)
                    del S[-2*k:]
                    self.push_raw(S, w, 2)
                    changed = True
                    break
            # merging equal neighbours is done by push_raw

    def expand_one(self, S, isL):
        # pop one copy of compound top of S and push its items (top = nearest head)
        w, n = S.pop()
        if n > 1: S.append((w, n - 1))
        items = self.words[w]
        seq = items if isL else tuple(reversed(items))
        # for L: left-to-right pushes put rightmost on top (nearest head) -- correct
        # for R: push rightmost first so leftmost ends on top
        for a, b in seq:
            self.push_raw(S, a, b)

    # ---- crossing a compound word ----
    def cross(self, q, d, w):
        key = (q, d, w)
        r = self.memo.get(key)
        if r is not None: return r
        items = self.words[w]
        sub = Nest.__new__(Nest)
        sub.__dict__.update(self.__dict__)  # share words/memo/T
        sub.L = []; sub.R = []
        if d == 1:
            for a, b in reversed(items): sub.R.append((a, b))
        else:
            for a, b in items: sub.L.append((a, b))
        sub.q = q; sub.d = d; sub.steps = 0; sub.nmacro = 0
        sub.halted = None; sub.nonhalt = None
        res = None
        lim = self.maxcross
        try:
            while True:
                fs = sub.R if sub.d == 1 else sub.L
                if not fs:
                    if sub.d == d:
                        # exited far side
                        bs = sub.L if d == 1 else sub.R
                        out = tuple(bs) if d == 1 else tuple(reversed(bs))
                        w2 = self.intern(out) if not (len(out) == 1 and out[0][1] == 1 and out[0][0] <= 1) else out[0][0]
                        res = ('through', sub.q, w2, sub.steps)
                    else:
                        res = ('bounce',)
                    break
                sub.basic(inner=True)
                lim -= 1
                if lim <= 0:
                    res = ('bounce',); break
        except Halt:
            res = ('bounce',)
        # sub may have interned words/memo: they are shared objects (lists/dicts) so fine
        self.memo[key] = res
        return res

    def basic(self, inner=False):
        self.nmacro += 1
        d = self.d
        fs, bs = (self.R, self.L) if d == 1 else (self.L, self.R)
        fisL = (d == -1)
        if not fs:
            if inner: raise RuntimeError
            w, n = 0, None
        else:
            w, n = fs[-1]
        q = self.q
        if w <= 1:
            tr = self.T[(q, w)]
            if tr is None:
                if inner: raise Halt
                self.halted = self.steps; return
            w2, d2, q2 = tr
            if d2 == d and q2 == q:
                if n is None:
                    self.nonhalt = 'runs off'; return
                fs.pop()
                self.steps += n
                self.push(bs, w2, n, not fisL)
                return
            if n is not None:
                if n == 1: fs.pop()
                else: fs[-1] = (w, n - 1)
            self.steps += 1
            self.q = q2
            if d2 == d:
                self.push(bs, w2, 1, not fisL)
            else:
                self.push(fs, w2, 1, fisL)
                self.d = d2
            return
        r = self.cross(q, d, w)
        if r[0] == 'bounce':
            self.expand_one(fs, fisL)
            return
        _, q2, w2, st = r
        if q2 == q:
            fs.pop()
            self.steps += st * n
            self.push(bs, w2, n, not fisL)
        else:
            if n == 1: fs.pop()
            else: fs[-1] = (w, n - 1)
            self.steps += st
            self.q = q2
            self.push(bs, w2, 1, not fisL)

    def run(self, nmax):
        while self.nmacro < nmax and self.halted is None and self.nonhalt is None:
            self.basic()

    # ---- output ----
    def cells(self, w):
        if w <= 1: return [w]
        out = []
        for a, b in self.words[w]:
            c = self.cells(a)
            out.extend(c * b)
        return out
    def tape(self):
        """return (leftcells list, rightcells list) with head between"""
        left = []
        for a, b in self.L: left.extend(self.cells(a) * b)
        right = []
        for a, b in reversed(self.R): right.extend(self.cells(a) * b)
        return left, right
    def show(self, w=None, depth=0):
        def s(w):
            if w <= 1: return str(w)
            return '(' + ' '.join(s(a) + ('' if b == 1 else '^%d' % b) for a, b in self.words[w]) + ')'
        Ls = ' '.join(s(a) + ('' if b == 1 else '^%d' % b) for a, b in self.L)
        Rs = ' '.join(s(a) + ('' if b == 1 else '^%d' % b) for a, b in reversed(self.R))
        return Ls + (' %s> ' if self.d == 1 else ' <%s ') % 'ABCDEF'[self.q] + Rs
