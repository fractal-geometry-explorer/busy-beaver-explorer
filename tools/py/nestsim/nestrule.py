"""Nest + one-level cycle rules (Ligocki-style diff rules) proved by symbolic replay on the nested tape."""
import sys, math
from nest import Nest, Halt

class Lin:
    __slots__ = ('c', 'a')
    def __init__(self, c=0, a=None):
        self.c = c; self.a = a or {}
    def __add__(self, o):
        if isinstance(o, int): return Lin(self.c + o, dict(self.a))
        a = dict(self.a)
        for k, v in o.a.items():
            a[k] = a.get(k, 0) + v
            if a[k] == 0: del a[k]
        return Lin(self.c + o.c, a)
    __radd__ = __add__
    def mul(self, m):
        return Lin(self.c * m, {k: v * m for k, v in self.a.items()}) if m else Lin(0)
    def __eq__(self, o):
        if isinstance(o, int): return not self.a and self.c == o
        return isinstance(o, Lin) and self.c == o.c and self.a == o.a
    def __hash__(self): return hash((self.c, tuple(sorted(self.a.items()))))
    def __repr__(self): return '%s+%s' % (self.c, self.a)

def addc(a, b):
    if isinstance(a, int) and isinstance(b, int): return a + b
    if isinstance(a, int): return b + a
    return a + b
def mulc(a, m):
    if isinstance(a, int): return a * m
    return a.mul(m)

class ProofFail(Exception):
    pass

class RNest(Nest):
    def __init__(self, tm, W=10, maxloop=5000, **kw):
        super().__init__(tm, **kw)
        self.W = W; self.maxloop = maxloop
        self.past = {}; self.rules = {}; self.fails = {}
        self.njumps = 0; self.nrules = 0

    def sig(self):
        W = self.W
        return (self.q, self.d, tuple(w for w, n in self.L[-W:]), tuple(w for w, n in self.R[-W:]),
                len(self.L) <= W, len(self.R) <= W)

    def run(self, nmax):
        while self.nmacro < nmax and self.halted is None and self.nonhalt is None:
            sg = self.sig()
            rl = self.rules.get(sg)
            if rl is not None:
                if self.apply(rl):
                    self.past.clear()
                    continue
            old = self.past.get(sg)
            if old is not None and rl is None and self.fails.get(sg, 0) < 2:
                nl = self.nmacro - old[0]
                if nl <= self.maxloop:
                    try:
                        r = self.prove(sg, old, nl)
                        self.rules[sg] = r; self.nrules += 1
                        if self.apply(r):
                            self.past.clear(); continue
                    except (ProofFail, Halt, RecursionError):
                        self.fails[sg] = self.fails.get(sg, 0) + 1
            self.past[sg] = (self.nmacro, [n for w, n in self.L[-self.W:]], [n for w, n in self.R[-self.W:]])
            if len(self.past) > 50000: self.past.clear()
            self.basic()

    # ---------- symbolic replay ----------
    def prove(self, sg, old, nl):
        W = self.W
        oL, oR = old[1], old[2]
        cL = [n for w, n in self.L[-W:]]; cR = [n for w, n in self.R[-W:]]
        nv = 0; mins = {}
        L = []; R = []
        homes = []
        for side, o, c, dst, words in ((0, oL, cL, L, sg[2]), (1, oR, cR, R, sg[3])):
            for i, (ov, cv) in enumerate(zip(o, c)):
                if ov != cv or cv >= 4:
                    dst.append((words[i], Lin(0, {nv: 1})))
                    mins[nv] = 1; homes.append((side, i)); nv += 1
                else:
                    dst.append((words[i], cv))
        q, d = sg[0], sg[1]
        boundL, boundR = sg[4], sg[5]   # True if the window holds the whole stack (blank beyond)
        steps = 0
        st = {'L': L, 'R': R}
        def need(e, extra):
            # e >= 1 + extra
            if isinstance(e, int):
                if e >= 1 + extra: return
                raise ProofFail('const')
            lo = e.c + sum(a * mins[v] for v, a in e.a.items() if a > 0)
            if any(a < 0 for a in e.a.values()): raise ProofFail('neg')
            if lo >= 1 + extra: return
            if len(e.a) == 1:
                (v, a), = e.a.items()
                if a == 1:
                    mins[v] = 1 + extra - e.c; return
            raise ProofFail('bound')
        def push(S, w, n, isL):
            if S and S[-1][0] == w:
                S[-1] = (w, addc(S[-1][1], n))
            else:
                S.append((w, n))
            # symbolic fold: same as concrete but equality on expressions
            self._fold(S, isL)
        for it in range(nl):
            fs, bs = (R, L) if d == 1 else (L, R)
            fisL = (d == -1)
            if not fs:
                if (d == 1 and not boundR) or (d == -1 and not boundL):
                    raise ProofFail('window')
                w, n = 0, None
            else:
                w, n = fs[-1]
            if w <= 1:
                tr = self.T[(q, w)]
                if tr is None: raise ProofFail('halt')
                w2, d2, q2 = tr
                if d2 == d and q2 == q:
                    if n is None: raise ProofFail('inf')
                    fs.pop(); steps = addc(steps, n)
                    push(bs, w2, n, not fisL); continue
                if n is not None:
                    if isinstance(n, int):
                        if n == 1: fs.pop()
                        else: fs[-1] = (w, n - 1)
                    else:
                        need(n, 1); fs[-1] = (w, addc(n, -1))
                steps = addc(steps, 1); q = q2
                if d2 == d: push(bs, w2, 1, not fisL)
                else: push(fs, w2, 1, fisL); d = d2
                continue
            r = self.cross(q, d, w)
            if r[0] == 'bounce':
                fs.pop()
                if not isinstance(n, int): need(n, 1)
                if n != 1: fs.append((w, addc(n, -1)))
                items = self.words[w]
                seq = items if fisL else tuple(reversed(items))
                for a, b in seq:
                    if fs and fs[-1][0] == a: fs[-1] = (a, addc(fs[-1][1], b))
                    else: fs.append((a, b))
                continue
            _, q2, w2, s1 = r
            if q2 == q:
                fs.pop(); steps = addc(steps, mulc(n, s1)) if not isinstance(n, int) else steps + n * s1
                push(bs, w2, n, not fisL)
            else:
                fs.pop()
                if not isinstance(n, int): need(n, 1)
                if n != 1: fs.append((w, addc(n, -1)))
                steps = addc(steps, s1); q = q2
                push(bs, w2, 1, not fisL)
        # end: must match the signature with counts = var + const
        if q != sg[0] or d != sg[1]: raise ProofFail('state')
        if len(L) < len(sg[2]) or len(R) < len(sg[3]): raise ProofFail('short')
        # the window must have exactly the same length (items beyond window not touched)
        if len(L) != len(sg[2]) or len(R) != len(sg[3]): raise ProofFail('len')
        deltas = {}
        cnt = 0
        for side, S, words in ((0, L, sg[2]), (1, R, sg[3])):
            for i, (w, n) in enumerate(S):
                if w != words[i]: raise ProofFail('word')
        # map variables
        k = 0
        for side, S, o, c in ((0, L, oL, cL), (1, R, oR, cR)):
            for i, (w, n) in enumerate(S):
                ov, cv = o[i], c[i]
                if ov != cv or cv >= 4:
                    v = k; k += 1
                    if isinstance(n, int) or set(n.a) != {v} or n.a[v] != 1: raise ProofFail('nonshift')
                    deltas[v] = n.c
                else:
                    if n != cv: raise ProofFail('constchg')
        if all(dv == 0 for dv in deltas.values()):
            raise ProofFail('zero')  # would be a cycler; let concrete run handle (never seen in holdouts)
        if not all(dv >= 0 for dv in deltas.values()) and False: pass
        consts = []
        for side, o, c in ((0, oL, cL), (1, oR, cR)):
            for i in range(len(o)):
                if not (o[i] != c[i] or c[i] >= 4): consts.append((side, i, c[i]))
        return (homes, deltas, mins, steps, nv, consts)

    def apply(self, rule):
        homes, deltas, mins, steps, nv, consts = rule
        W = self.W
        for side, i, cv in consts:
            S = self.L if side == 0 else self.R
            if S[len(S) - min(W, len(S)) + i][1] != cv: return False
        xs = []
        for side, i in homes:
            S = self.L if side == 0 else self.R
            base = len(S) - min(W, len(S))
            xs.append(S[base + i][1])
        # number of cycles
        k = None
        for v, dv in deltas.items():
            if xs[v] < mins[v]: return False
            if dv < 0:
                kk = (xs[v] - mins[v]) // (-dv) + 1
                k = kk if k is None or kk < k else k
        if k is None:
            self.nonhalt = 'rule repeats forever'
            return True
        if k < 2: return False
        # steps sum over cycles: steps is Lin in xs (or int); x_v at cycle j = xs[v] + j*dv
        if isinstance(steps, int):
            tot = steps * k
        else:
            tot = steps.c * k
            for v, a in steps.a.items():
                tot += a * (xs[v] * k + deltas[v] * k * (k - 1) // 2)
        for idx, (side, i) in enumerate(homes):
            S = self.L if side == 0 else self.R
            base = len(S) - min(W, len(S))
            w, n = S[base + i]
            S[base + i] = (w, n + deltas[idx] * k)
        self.steps += tot
        self.njumps += 1
        self.nmacro += 1
        return True

    def _fold(self, S, isL):
        self.fold(S, isL, symbolic=True)
