"""wsim: run-length simulator on variable words, with nested symbolic rules checked at head turns.

The tape is two stacks of runs [word, count]; a word is a string of cells listed outward from the head, so the
same code serves both sides.  The head faces the top run of one side and crosses one copy of its word:
  * if it leaves through the far end in the same state, the whole run is crossed at once (chain step);
  * if it leaves through the far end in another state, one copy is crossed;
  * if it comes back out of the near end, that copy is rewritten in place and the head turns.
Crossed words are pushed on the other side.  After each push the top of a side is regrouped (pieces that spell the
word of the run beneath join it; two equal groups of pieces become a run of 2).  Regrouping only re-describes the
same cells, so the tape is exact at every step.  Rules: as in tsim2 (shape seen at a turn, symbolic replay with the
large counts as variables, inner rules allowed when their iteration count is linear).
"""
import sys, time
INF = -1
MAXW = 30

def parse(m):
    T = {}
    for qi, row in enumerate(m.split("_")):
        for b in (0, 1):
            t = row[3*b:3*b+3]
            T[(qi, b)] = None if t[0] in "-H" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    return T

class ProofFail(Exception): pass

class Lin:
    __slots__ = ("c", "a")
    def __init__(self, c=0, a=None): self.c = c; self.a = a if a is not None else {}
    def __repr__(self): return "%d+%s" % (self.c, self.a)

def ladd(x, y, mul=1):
    xi = isinstance(x, int); yi = isinstance(y, int)
    if xi and yi: return x + mul*y
    if yi: return Lin(x.c + mul*y, dict(x.a))
    a = {} if xi else dict(x.a)
    for v, t in y.a.items():
        n = a.get(v, 0) + mul*t
        if n: a[v] = n
        else: a.pop(v, None)
    c = (x if xi else x.c) + mul*y.c
    return c if not a else Lin(c, a)

def lmul(x, k):
    if isinstance(k, int):
        if isinstance(x, int): return x*k
        x, k = k, x
    if not isinstance(x, int): raise ProofFail("nonlinear")
    if x == 0: return 0
    return Lin(k.c*x, {v: t*x for v, t in k.a.items()})

def is1(c): return isinstance(c, int) and c == 1

class Sim:
    def __init__(self, m, maxloop=100000, thresh=3, maxw=MAXW):
        self.T = parse(m); self.memo = {}; self.maxw = maxw
        self.L = [["0", INF]]; self.R = [["0", INF]]
        self.q = 0; self.d = 1; self.steps = 0; self.exact = True
        self.nmacro = 0; self.events = 0
        self.halted = False; self.nonhalt = None
        self.hist = {}; self.fail = {}; self.maxloop = maxloop; self.thresh = thresh
        self.maxruns = 4000; self.toowide = False
        self.rules = {}; self.nrules = 0; self.njumps = 0; self.proofcost = 0

    def trans(self, q, w, d):
        """head in state q enters word w (cells outward) moving outward; d = +1 if outward is R"""
        key = (q, w, d); r = self.memo.get(key)
        if r is not None: return r
        cells = [int(ch) for ch in w]; n = len(cells); pos = 0; st = 0; seen = set()
        while True:
            s = (q, pos, tuple(cells))
            if s in seen: r = ("loop",); break
            seen.add(s)
            t = self.T[(q, cells[pos])]
            if t is None: r = ("halt", st+1, "".join(map(str, cells))); break
            cells[pos] = t[0]; pos += 1 if t[1] == d else -1; q = t[2]; st += 1
            if pos == n: r = ("cross", "".join(map(str, reversed(cells))), q, st); break
            if pos < 0: r = ("back", "".join(map(str, cells)), q, st); break
        self.memo[key] = r; return r

    def push(self, side, w, c):
        top = side[-1]
        if top[0] == w:
            if top[1] != INF: top[1] = ladd(top[1], c)
        else:
            side.append([w, c])
        if isinstance(c, int) and c < self.thresh: self.regroup(side)

    def regroup(self, side):
        """re-describe the small runs at the top of a side (exact: same cells)"""
        maxw = self.maxw; th = self.thresh
        n = len(side); j = n - 1; parts = []; tot = 0
        while j >= 1:
            w, c = side[j]
            if not (isinstance(c, int) and c < th): break
            if tot + len(w)*c > 3*maxw: break
            parts.append(w*c); tot += len(w)*c; j -= 1
        if len(parts) < 2: return
        S = "".join(parts)          # outward; its deep end touches side[j]
        b = side[j]; w = b[0]; lw = len(w); r = 0
        while len(S) - (r+1)*lw >= 0 and S[len(S)-(r+1)*lw:len(S)-r*lw] == w: r += 1
        if r:
            if b[1] != INF: b[1] = ladd(b[1], r)
            S = S[:len(S)-r*lw]
            del side[j+1:]
            if S: side.append([S, 1])
            return
        best = None
        for p in range(1, maxw + 1):
            if 2*p > len(S): break
            X = S[-p:]; r = 1
            while len(S) - (r+1)*p >= 0 and S[len(S)-(r+1)*p:len(S)-r*p] == X: r += 1
            if r >= 2 and (best is None or r*p > best[0]*best[1]): best = (r, p)
        if best is None: return
        r, p = best
        if r*p < len(parts[-1]) + 1 and len(parts) < 3: return
        X = S[-p:]; S = S[:len(S)-r*p]
        del side[j+1:]
        side.append([X, r])
        if S: side.append([S, 1])

    def need(self, e, lo, mins):
        if isinstance(e, int):
            if e >= lo: return
            raise ProofFail("const bound")
        b = e.c
        for v, a in e.a.items():
            if a < 0: raise ProofFail("neg coef")
            b += a*mins[v]
        if b >= lo: return
        if len(e.a) == 1:
            (v, a), = e.a.items()
            if a == 1: mins[v] = lo - e.c; return
        raise ProofFail("bound")

    def basic(self, st, mins):
        L, R, q, d = st
        stack, other = (R, L) if d == 1 else (L, R)
        top = stack[-1]; w, cnt = top
        tr = self.trans(q, w, d)
        kind = tr[0]
        if kind in ("halt", "loop"):
            if mins is not None: raise ProofFail(kind)
            if kind == "halt":
                self.halted = True
                if cnt != INF:
                    if cnt == 1: stack.pop()
                    else: top[1] = cnt - 1
                stack.append([tr[2], 1])
                return tr[1]
            self.nonhalt = "loop inside one word"; return 0
        _, w2, nq, s = tr
        if kind == "cross" and nq == q:
            if cnt == INF:
                if mins is not None: raise ProofFail("inf")
                self.nonhalt = "runs off into the blank tape"; return 0
            stack.pop()
            self.push(other, w2, cnt)
            return lmul(cnt, s)
        if cnt != INF:
            if isinstance(cnt, int):
                if cnt == 1: stack.pop()
                else: top[1] = cnt - 1
            else:
                self.need(cnt, 2, mins)
                top[1] = ladd(cnt, -1)
        if kind == "cross":
            self.push(other, w2, 1)
        else:
            self.push(stack, w2, 1)
            st[3] = -d
        st[2] = nq
        return s

    def sig(self, st, mins):
        L, R, q, d = st; th = self.thresh
        def small(c):
            if c == INF: return 2
            if isinstance(c, int): return 1 if c < th else 0
            self.need(c, th, mins); return 0
        return (q, d, tuple(r[0] for r in L), tuple(r[0] for r in R),
                tuple(small(r[1]) for r in L), tuple(small(r[1]) for r in R))

    def apply(self, st, rule, mins):
        rmins, deltas, rsteps, pos = rule
        xs = [st[si][i][1] for si, i in pos]
        concrete = all(isinstance(x, int) for x in xs)
        if concrete:
            for x, m in zip(xs, rmins):
                if x < m: return False, 0
        else:
            for x, m in zip(xs, rmins): self.need(x, m, mins)
        dec = [i for i, dl in enumerate(deltas) if dl < 0]
        if not dec:
            if mins is not None: raise ProofFail("inner rule repeats forever")
            self.nonhalt = "a proved rule with no shrinking count repeats forever"; return True, 0
        if all(isinstance(xs[i], int) for i in dec):
            k = min((xs[i] - rmins[i])//(-deltas[i]) + 1 for i in dec)
        elif len(dec) == 1 and deltas[dec[0]] == -1:
            k = ladd(xs[dec[0]], -rmins[dec[0]] + 1)
        else:
            raise ProofFail("iteration count not linear")
        for j, (si, i) in enumerate(pos):
            st[si][i][1] = ladd(xs[j], lmul(k, deltas[j]))
        steps = None
        if rsteps is not None and isinstance(k, int) and concrete:
            c, a = rsteps
            steps = k*c
            for v, t in a.items():
                steps += t*(k*xs[v] + deltas[v]*(k*(k-1)//2))
        for side in (st[0], st[1]):
            side[:] = [r for r in side if not (isinstance(r[1], int) and r[1] == 0)]
            j = 1
            while j < len(side):
                if side[j][0] == side[j-1][0]:
                    if side[j-1][1] != INF: side[j-1][1] = ladd(side[j-1][1], side[j][1])
                    del side[j]
                else: j += 1
        return True, steps

    def try_rules(self, st, sg, mins):
        rl = self.rules.get(sg)
        if not rl: return False, 0
        for r in rl:
            ok, s = self.apply(st, r, mins)
            if ok: return True, s
        return False, 0

    def prove(self, sg0, limit):
        th = self.thresh; nv = 0; mins = []; pos = []
        def mk(si, side):
            nonlocal nv
            out = []
            for i, (s, c) in enumerate(side):
                if c != INF and c >= th:
                    out.append([s, Lin(0, {nv: 1})]); mins.append(th); pos.append((si, i)); nv += 1
                else: out.append([s, c])
            return out
        st = [mk(0, self.L), mk(1, self.R), self.q, self.d]
        steps = 0; exact = True; n = 0
        while True:
            pd = st[3]
            s = self.basic(st, mins); n += 1
            steps = ladd(steps, s)
            if st[3] != pd:
                sg = self.sig(st, mins)
                if sg == sg0: break
                ok, s = self.try_rules(st, sg, mins)
                if ok:
                    n += 1
                    if s is None: exact = False
                    else: steps = ladd(steps, s)
                    sg = self.sig(st, mins)
                    if sg == sg0: break
            if n > limit: raise ProofFail("too long")
        self.proofcost += n
        deltas = []
        for j, (si, i) in enumerate(pos):
            c = st[si][i][1]
            if isinstance(c, int) or c.a != {j: 1}: raise ProofFail("mix")
            deltas.append(c.c)
        for si, side in ((0, self.L), (1, self.R)):
            for i, (s, c) in enumerate(side):
                if c == INF or c < th:
                    if st[si][i][1] != c: raise ProofFail("const")
        if exact:
            rs = (steps, {}) if isinstance(steps, int) else (steps.c, dict(steps.a))
        else: rs = None
        return (mins, deltas, rs, pos)

    def run(self, max_time=None, max_events=None):
        t0 = time.time(); st = [self.L, self.R, self.q, self.d]
        try:
            while not self.halted and self.nonhalt is None:
                if max_events is not None and self.events >= max_events: break
                if max_time is not None and (self.events & 1023) == 0 and time.time() - t0 > max_time: break
                pd = st[3]
                s = self.basic(st, None)
                self.steps += s; self.nmacro += 1; self.events += 1
                if self.halted or self.nonhalt: break
                if st[3] == pd: continue
                if len(st[0]) + len(st[1]) > self.maxruns: self.toowide = True; break
                sg = self.sig(st, None)
                ok, s = self.try_rules(st, sg, None)
                if ok:
                    self.events += 1; self.njumps += 1
                    if s is None: self.exact = False
                    else: self.steps += s
                    continue
                h = self.hist.get(sg)
                if h is not None and self.events - h <= self.maxloop:
                    f = self.fail.get(sg)
                    if (f is None or self.events - f > 8*(self.events - h)) and self.proofcost < 2*self.nmacro + 10**6:
                        self.q, self.d = st[2], st[3]
                        try:
                            r = self.prove(sg, 2*(self.events - h) + 20)
                            self.rules.setdefault(sg, []).append(r); self.nrules += 1
                            ok, s = self.apply(st, r, None)
                            if ok:
                                self.events += 1; self.njumps += 1
                                if s is None: self.exact = False
                                else: self.steps += s
                                continue
                        except ProofFail:
                            self.fail[sg] = self.events
                            if len(self.fail) > 300000: self.fail.clear()
                self.hist[sg] = self.events
                if len(self.hist) > 100000: self.hist.clear()
                if len(self.rules) > 300000: self.rules.clear()
        finally:
            self.q, self.d = st[2], st[3]

    def ones(self):
        return sum(w.count("1")*c for w, c in self.L + self.R if c != INF)

    def tape_str(self, maxlen=400):
        def c(x): return str(x) if x < 10**12 else mag(x)
        l = " ".join("%s^%s" % (w[::-1], c(n)) for w, n in self.L[1:])
        r = " ".join("%s^%s" % (w, c(n)) for w, n in reversed(self.R[1:]))
        mid = (" %s> " if self.d == 1 else " <%s ") % "ABCDEFGH"[self.q]
        s = l + mid + r
        return s if len(s) <= maxlen else s[:maxlen//2] + " ... " + s[-maxlen//2:]

def mag(n):
    if n < 10**4000: return "10^%d" % (len(str(n))-1)
    return "10^%d" % int(n.bit_length()*0.30103)

def maxcount(s):
    return max([c for c in [r[1] for r in s.L + s.R] if c != INF] + [0])

if __name__ == "__main__":
    m = sys.argv[1]; sec = float(sys.argv[2])
    s = Sim(m); t0 = time.time()
    while not s.halted and s.nonhalt is None and not s.toowide and time.time() - t0 < sec:
        s.run(max_time=min(10, sec - (time.time()-t0)))
        print("%.0fs macro %d steps%s %s maxcount %s runs %d rules %d jumps %d" % (time.time()-t0, s.nmacro, "" if s.exact else ">=", mag(s.steps), mag(maxcount(s)), len(s.L)+len(s.R), s.nrules, s.njumps), flush=True)
    print("HALT" if s.halted else (s.nonhalt or ("too many runs" if s.toowide else "no decision")), "steps%s" % ("" if s.exact else ">="), mag(s.steps), "ones", mag(s.ones()))
    print(s.tape_str())
