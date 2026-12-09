"""k-gram closed-position-set search over the TOKEN model (macro.py), with abstract numbers.
Numbers: exact below CAP, ('B', x mod M) at or above CAP; 'I' = the infinite run at the right end; L bottom 'E' (value 0).
If no halting phase is reachable the token model never halts (not a Lean proof)."""
import sys, itertools
CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 12
K = int(sys.argv[1]) if len(sys.argv) > 1 else 2
M = int(sys.argv[3]) if len(sys.argv) > 3 else 4
I = 'I'
def norm(v):
    return v if v < CAP else ('B', v % M)
def add(x, c):
    if x == I: return I
    if isinstance(x, tuple): return ('B', (x[1] + c) % M)
    return norm(x + c)
def addv(x, y):
    if x == I or y == I: return I
    if isinstance(y, tuple): x, y = y, x
    if isinstance(x, tuple):
        return ('B', (x[1] + (y[1] if isinstance(y, tuple) else y)) % M)
    return norm(x + y)
def sub(x, c):
    """all abstract values of x - c (x >= c assumed)"""
    if x == I: return [I]
    if isinstance(x, tuple):
        out = [('B', (x[1] - c) % M)]
        for v in range(max(0, CAP - c), CAP):
            if v % M == (x[1] - c) % M: out.append(v)
        return out
    return [x - c]
def ge(x, c):  # x >= c ?
    return x == I or isinstance(x, tuple) or x >= c
def eq(x, c):
    return x != I and not isinstance(x, tuple) and x == c
def parity(x):
    return x[1] % 2 if isinstance(x, tuple) else x % 2
def half_minus_one(n):  # n even: n/2 - 1, saturated at K+1
    if isinstance(n, tuple): return K + 1
    return min(n // 2 - 1, K + 1)
def lval(t):
    return 0 if t == 'E' else t

class Sys:
    def __init__(self):
        self.GL = set(); self.GR = set(); self.seen = set(); self.todo = []; self.halts = []
    def popL(self, w):
        for g in list(self.GL):
            if g[:-1] == w[1:]:
                yield lval(w[0]), g
    def popR(self, w):
        for g in list(self.GR):
            if g[:-1] == w[1:]:
                yield w[0], g
    def pushL(self, w, t):
        nw = (t,) + w[:-1]; self.GL.add(nw); return nw
    def pushR(self, w, t):
        nw = (t,) + w[:-1]; self.GR.add(nw); return nw
    def add(self, c):
        if c not in self.seen:
            self.seen.add(c); self.todo.append(c)
    def succ(self, c):
        ph, x, y, Lw, Rw = c
        out = []
        if ph == 'LS':
            n = x
            if parity(n) == 1:
                if eq(n, 1): out.append(('Ds', 2, None, Lw, Rw))
                else:
                    for cb in sub(n, 2):
                        out.append(('Fs', cb, None, self.pushL(Lw, 2), Rw))
            else:
                for a, L1 in self.popL(Lw):
                    for b, L2 in self.popL(L1):
                        R1 = Rw
                        for _ in range(half_minus_one(n)):
                            R1 = self.pushR(R1, 1)
                        R1 = self.pushR(R1, a)
                        out.append(('LS', add(b, 3), None, L2, R1))
        elif ph == 'Fs':
            cb = x
            for z, R1 in self.popR(Rw):
                if z == I:
                    out.append(('LS', add(cb, 3), None, Lw, Rw))
                elif eq(z, 1): out.append(('Fs', add(cb, 2), None, Lw, R1))
                elif eq(z, 2): out.append(('Ds', add(cb, 3), None, Lw, R1))
                elif eq(z, 3): self.halts.append(('Fs3', c))
                elif eq(z, 0):
                    for b, L1 in self.popL(Lw):
                        for zn, R2 in self.popR(R1):
                            r = addv(add(cb, 1), zn)
                            if zn == I: R2 = R1
                            out.append(('Es', r, add(b, 1), L1, R2))
                else:
                    for zz in sub(z, 4):
                        out.append(('LS', add(cb, 3), None, Lw, self.pushR(R1, zz)))
        elif ph == 'Ds':
            cb = x
            for z, R1 in self.popR(Rw):
                if z == I:
                    out.append(('Es', I, 0, self.pushL(Lw, cb), Rw)); continue
                if eq(z, 0): out.append(('LS', cb, None, Lw, R1)); continue
                L1 = self.pushL(Lw, cb)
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
    def run(self, maxn=10**7):
        Lw = ('E',) * K; Rw = (I,) * K
        self.GL.add(Lw); self.GR.add(Rw)
        self.add(('LS', 1, None, Lw, Rw))
        while True:
            gl, gr = len(self.GL), len(self.GR)
            # (re)explore everything
            self.todo = list(self.seen)
            while self.todo:
                c = self.todo.pop()
                for d in self.succ(c): self.add(d)
                if self.halts: return False
                if len(self.seen) > maxn: return None
            if len(self.GL) == gl and len(self.GR) == gr: return True

s = Sys(); res = s.run()
print('K=%d CAP=%d M=%d result=%s configs=%d GL=%d GR=%d' % (K, CAP, M, res, len(s.seen), len(s.GL), len(s.GR)))
if s.halts:
    print('halt:', s.halts[0])
