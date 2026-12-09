"""k-gram closed-position-set search over the TOKEN model (macro.py), with abstract numbers and grouped 1-runs.
R tokens: zero-run lengths z != 1, or ('G', j) = j consecutive runs of length 1 (j >= 1); 'I' = infinite right end.
L tokens: closed block lengths; 'E' = blank (value 0) below the bottom.
Numbers: exact below CAP, ('B', x mod M) at or above CAP.  Result True = no halting phase reachable in the
abstraction, so the TOKEN model never halts from blank tape."""
import sys
K = int(sys.argv[1]) if len(sys.argv) > 1 else 2
CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 12
M = int(sys.argv[3]) if len(sys.argv) > 3 else 8
I = 'I'
def isB(x): return isinstance(x, tuple) and x[0] == 'B'
def isG(x): return isinstance(x, tuple) and x[0] == 'G'
def norm(v): return v if v < CAP else ('B', v % M)
def add(x, c):
    if x == I: return I
    if isB(x): return ('B', (x[1] + c) % M)
    return norm(x + c)
def addv(x, y):
    if x == I or y == I: return I
    if isB(y): x, y = y, x
    if isB(x): return ('B', (x[1] + (y[1] if isB(y) else y)) % M)
    return norm(x + y)
def sub(x, c):
    if x == I: return [I]
    if isB(x):
        out = [('B', (x[1] - c) % M)]
        out += [v for v in range(max(0, CAP - c), CAP) if v % M == (x[1] - c) % M]
        return out
    return [x - c] if x >= c else []
def eq(x, c): return x != I and not isB(x) and x == c
def parity(x): return x[1] % 2 if isB(x) else x % 2
def mul2(x):   # 2*x
    if isB(x): return [('B', (2 * x[1] + d) % M) for d in (0, M)] if True else None
    return [norm(2 * x)]
def half(n):   # n even -> n/2 (all abstract possibilities)
    if isB(n): return [('B', v % M) for v in (n[1] // 2, n[1] // 2 + M // 2)]
    return [n // 2]
def lval(t): return 0 if t == 'E' else t

class Sys:
    def __init__(self):
        self.GL = set(); self.GR = set(); self.seen = set(); self.halts = []; self.par = {}
    def pop(self, G, w):
        for g in list(G):
            if g[:-1] == w[1:]:
                yield w[0], g
    def push(self, G, w, t):
        nw = (t,) + w[:-1]; G.add(nw); return nw
    def settop(self, G, w, t):
        nw = (t,) + w[1:]; G.add(nw); return nw
    # pop one R run (z), splitting groups
    def popR1(self, w):
        for t, w1 in self.pop(self.GR, w):
            if isG(t):
                j = t[1]
                if eq(j, 1): yield 1, w1
                else:
                    for jj in sub(j, 1):
                        yield 1, self.push(self.GR, w1, ('G', jj))
            elif t == I: yield I, w
            else: yield t, w1
    def pushR(self, w, z):
        return self.push(self.GR, w, z)
    def pushRones(self, w, j):  # j >= 1 abstract
        t = w[0]
        if isG(t):
            return self.settop(self.GR, w, ('G', addv(t[1], j)))
        return self.push(self.GR, w, ('G', j))
    def succ(self, c):
        ph, x, y, Lw, Rw = c
        out = []
        if ph == 'LS':
            n = x
            if parity(n) == 1:
                if eq(n, 1): out.append(('Ds', 2, None, Lw, Rw))
                else:
                    for cb in sub(n, 2):
                        out.append(('Fs', cb, None, self.push(self.GL, Lw, 2), Rw))
            else:
                for a, L1 in self.pop(self.GL, Lw):
                    a = lval(a)
                    for b, L2 in self.pop(self.GL, L1):
                        b = lval(b)
                        for h in half(n):
                            for j in sub(h, 1):
                                R1 = Rw if eq(j, 0) else self.pushRones(Rw, j)
                                out.append(('LS', add(b, 3), None, L2, self.pushR(R1, a)))
        elif ph == 'Fs':
            cb = x
            for t, R1 in self.pop(self.GR, Rw):
                if isG(t):
                    for d in mul2(t[1]): out.append(('Fs', addv(cb, d), None, Lw, R1))
                    continue
                z = t
                if z == I: out.append(('LS', add(cb, 3), None, Lw, Rw))
                elif eq(z, 2): out.append(('Ds', add(cb, 3), None, Lw, R1))
                elif eq(z, 3): self.halts.append(('Fs3', c))
                elif eq(z, 0):
                    for b, L1 in self.pop(self.GL, Lw):
                        b = lval(b)
                        for zn, R2 in self.popR1(R1):
                            out.append(('Es', addv(add(cb, 1), zn), add(b, 1), L1, R2))
                else:
                    for zz in sub(z, 4):
                        out.append(('LS', add(cb, 3), None, Lw, self.pushR(R1, zz)))
        elif ph == 'Ds':
            cb = x
            for z, R1 in self.popR1(Rw):
                if z == I: out.append(('Es', I, 0, self.push(self.GL, Lw, cb), Rw)); continue
                if eq(z, 0): out.append(('LS', cb, None, Lw, R1)); continue
                L1 = self.push(self.GL, Lw, cb)
                if eq(z, 1): out.append(('Fs', 1, None, L1, R1))
                else:
                    for r in sub(z, 1): out.append(('Es', r, 0, L1, R1))
        elif ph == 'Es':
            r, cb = x, y
            if r == I: out.append(('LS', add(cb, 2), None, Lw, Rw))
            elif eq(r, 1): out.append(('Ds', add(cb, 2), None, Lw, Rw))
            elif eq(r, 2): self.halts.append(('Es2', c))
            else:
                for rr in sub(r, 3):
                    out.append(('LS', add(cb, 2), None, Lw, self.pushR(Rw, rr)))
        return out
    def run(self, maxn=3 * 10**6):
        Lw = ('E',) * K; Rw = (I,) * K
        self.GL.add(Lw); self.GR.add(Rw)
        c0 = ('LS', 1, None, Lw, Rw); self.seen.add(c0); self.par[c0] = None
        while True:
            gl, gr = len(self.GL), len(self.GR)
            todo = list(self.seen)
            while todo:
                c = todo.pop()
                for d in self.succ(c):
                    if d not in self.seen:
                        self.seen.add(d); self.par[d] = c; todo.append(d)
                if self.halts: return False
                if len(self.seen) > maxn: return None
            if len(self.GL) == gl and len(self.GR) == gr: return True
    def path(self, c):
        p = []
        while c is not None: p.append(c); c = self.par[c]
        return p[::-1]

if __name__ == '__main__':
    s = Sys(); res = s.run()
    print('K=%d CAP=%d M=%d result=%s configs=%d GL=%d GR=%d' % (K, CAP, M, res, len(s.seen), len(s.GL), len(s.GR)))
    if s.halts:
        print('halt', s.halts[0][0])
        for c in s.path(s.halts[0][1])[-25:]: print('  ', c)
