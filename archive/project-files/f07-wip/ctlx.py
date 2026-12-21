"""ctlx: closed tape languages from windows of K cells plus features computed by small automata (far cell first).

Abstract half-tape = (window of the K cells nearest the head, with # = 'this cell and all beyond are 0', features).
A feature (w, p) is the number of trailing copies of the word w, modulo p, tracked KMP-style.
The closure is the one of tools/py/bbtools/ctl.py and tools/lean/TM/CTL.lean (edges (q, x, q'): q = x pushed on q').
"""
import sys
from collections import deque, defaultdict
H = 2

def parse(m):
    T = []
    for g in m.split('_'):
        row = []
        for r in range(2):
            t = g[3 * r:3 * r + 3]
            row.append(None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65))
        T.append(row)
    return T

class Feat:
    def __init__(self, w, p):
        self.w = [int(c) for c in w]; self.p = p; L = len(self.w)
        # fallback[r][x] = longest prefix of w that is a suffix of w[:r] + x (proper, < L unless full match handled)
        self.fb = {}
        for r in range(L):
            for x in (0, 1):
                s = self.w[:r] + [x]
                k = min(len(s), L)
                while k > 0 and s[len(s) - k:] != self.w[:k]: k -= 1
                self.fb[(r, x)] = k
        self.init = (0, 0)
    def step(self, f, x):
        j, r = f
        L = len(self.w)
        if x == self.w[r]:
            r += 1
            if r == L: return ((j + 1) % self.p if self.p else min(j + 1, 1), 0)
            return (j, r)
        k = self.fb[(r, x)]
        if k == L: return (1 % self.p, 0)
        return (0, k)

class Side:
    def __init__(self, K, feats):
        self.K = K; self.feats = feats
        self.blank = ((H,) * K, tuple(f.init for f in feats))
        self.ids = {self.blank: 0}; self.states = [self.blank]
        self.edges = set(); self.pops = defaultdict(set)   # pops[q] = {(x, q')}
    def push(self, q, x):
        w, f = self.states[q]
        if x == 0 and w[0] == H:
            return q, False
        nw = (x,) + w[:self.K - 1]
        nf = tuple(ft.step(fv, x) for ft, fv in zip(self.feats, f))
        st = (nw, nf)
        i = self.ids.get(st)
        if i is None:
            i = len(self.states); self.ids[st] = i; self.states.append(st)
        new = (x, q) not in self.pops[i]
        if new:
            self.pops[i].add((x, q)); self.edges.add((i, x, q))
        return i, new
    def getpops(self, q):
        r = list(self.pops[q])
        if q == 0: r.append((0, 0))
        return r

def search(machine, K, featsL, featsR, maxcfg=3000000, KR=None, start=None):
    T = parse(machine)
    SL = Side(K, [Feat(*f) for f in featsL]); SR = Side(KR or K, [Feat(*f) for f in featsR])
    S = set(); todo = deque()
    byL = defaultdict(list); byR = defaultdict(list)
    halts = []
    pred = {}
    def add(c, frm=None):
        if c not in S:
            pred[c] = frm
            S.add(c); todo.append(c); byL[c[1]].append(c); byR[c[2]].append(c)
    if start is None:
        add((0, 0, 0))
    else:
        st, lc, rc = start          # cells far -> near; rc ends with the head cell
        ql = 0
        for x in lc: ql, _ = SL.push(ql, x)
        qr = 0
        for x in rc: qr, _ = SR.push(qr, x)
        add((st, ql, qr))
    while todo:
        if len(S) > maxcfg: return None, SL, SR, S, 'too big'
        s, ql, qr = c = todo.popleft()
        for x, qr2 in SR.getpops(qr):
            t = T[s][x]
            if t is None:
                halts.append((c, x)); 
                return None, SL, SR, S, ('halt', c, x, pred)
            w, d, s2 = t
            if d == 1:
                ql2, new = SL.push(ql, w)
                if new:
                    for c2 in byL[ql2]: todo.append(c2)
                add((s2, ql2, qr2), c)
            else:
                a, new = SR.push(qr2, w)
                if new:
                    for c2 in byR[a]: todo.append(c2)
                for y, ql2 in SL.getpops(ql):
                    b, new = SR.push(a, y)
                    if new:
                        for c2 in byR[b]: todo.append(c2)
                    add((s2, ql2, b), c)
    return True, SL, SR, S, 'closed'

if __name__ == '__main__':
    m = sys.argv[1]; K = int(sys.argv[2])
    fl = eval(sys.argv[3]) if len(sys.argv) > 3 else []
    fr = eval(sys.argv[4]) if len(sys.argv) > 4 else []
    ok, SL, SR, S, why = search(m, K, fl, fr)
    print(ok, why if ok else str(why)[:200], 'configs', len(S), 'L states', len(SL.states), 'R states', len(SR.states))


class TokSide:
    """abstract half-tape = its last n tokens (far -> near): constant runs and alternating runs with length classes"""
    def __init__(self, n, T=3, pc=6, pa=2):
        self.n = n; self.T = T; self.pc = pc; self.pa = pa
        self.blank = ('#',)
        self.ids = {self.blank: 0}; self.states = [self.blank]
        self.edges = set(); self.pops = defaultdict(set)
        self.memo = {}
    def inc(self, cls, p):
        T = self.T
        if cls < T: return cls + 1
        if p == 0: return T
        if cls == T: return T + 1
        return T + 1 + ((cls - T) % p)
    def push(self, q, x):
        r = self.memo.get((q, x))
        if r is None:
            st = self.states[q]
            last = st[-1]
            if last == '#':
                ns = st if x == 0 else st + (('c', 1, 1),)
            elif last[0] == 'c':
                _, sym, cls = last
                if x == sym: ns = st[:-1] + (('c', sym, self.inc(cls, self.pc)),)
                elif cls == 1: ns = st[:-1] + (('a', x, 2),)
                else: ns = st + (('c', x, 1),)
            else:
                _, sym, cls = last
                if x != sym: ns = st[:-1] + (('a', x, self.inc(cls, self.pa)),)
                else: ns = st + (('c', x, 1),)
            if len(ns) > self.n: ns = ns[len(ns) - self.n:]
            r = self.ids.get(ns)
            if r is None:
                r = len(self.states); self.ids[ns] = r; self.states.append(ns)
            self.memo[(q, x)] = r
        if r == q and q == 0: return q, False
        new = (x, q) not in self.pops[r]
        if new:
            self.pops[r].add((x, q)); self.edges.add((r, x, q))
        return r, new
    def getpops(self, q):
        r = list(self.pops[q])
        if q == 0: r.append((0, 0))
        return r
    def show(self, q):
        o = []
        for t in self.states[q]:
            o.append('#' if t == '#' else (f"{t[1]}^{t[2]}" if t[0] == 'c' else f"alt{t[2]}:{t[1]}"))
        return ' '.join(o)


def search2(machine, SL, SR, maxcfg=3000000, start=None, stop_on_halt=True):
    T = parse(machine)
    S = set(); todo = deque()
    byL = defaultdict(list); byR = defaultdict(list)
    pred = {}
    halts = []
    def add(c, frm=None):
        if c not in S:
            pred[c] = frm
            S.add(c); todo.append(c); byL[c[1]].append(c); byR[c[2]].append(c)
    if start is None:
        add((0, 0, 0))
    else:
        st, lc, rc = start
        ql = 0
        for x in lc: ql, _ = SL.push(ql, x)
        qr = 0
        for x in rc: qr, _ = SR.push(qr, x)
        add((st, ql, qr))
    while todo:
        if len(S) > maxcfg: return None, S, 'too big', pred
        s, ql, qr = c = todo.popleft()
        for x, qr2 in SR.getpops(qr):
            t = T[s][x]
            if t is None:
                halts.append((c, x))
                if stop_on_halt: return None, S, ('halt', c, x), pred
                continue
            w, d, s2 = t
            if d == 1:
                ql2, new = SL.push(ql, w)
                if new:
                    todo.extend(byL[ql2])
                add((s2, ql2, qr2), c)
            else:
                a, new = SR.push(qr2, w)
                if new:
                    todo.extend(byR[a])
                for y, ql2 in SL.getpops(ql):
                    b, new = SR.push(a, y)
                    if new:
                        todo.extend(byR[b])
                    add((s2, ql2, b), c)
    return (not halts), S, ('closed', halts), pred
