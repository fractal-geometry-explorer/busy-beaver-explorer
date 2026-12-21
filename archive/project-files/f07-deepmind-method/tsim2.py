"""tsim2: K-block run-length simulator with nested symbolic rules, checked at head turns.

Tape: two stacks of runs [block, count] (count int, INF for the blank end, or Lin in proofs).  At every turn of the
head the configuration's shape (state, direction, block of every run, which counts are small) is looked up:
  * a proved rule for that shape is applied as many times as its minimums allow;
  * otherwise, if the shape was seen before, the run from here until the shape comes back is replayed with every
    large count replaced by a variable.  Inner rules may be applied inside the replay when their number of
    iterations is linear in the variables (one shrinking count, by 1 per iteration) or fixed.  If the replay returns
    to the shape with each variable changed by a constant and the small counts unchanged, that is a proof of the
    rule for all values above the minimums the replay needed.
Nothing is guessed.  A proved rule with no shrinking count repeats forever (non-halting).
"""
import sys, time
INF = -1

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
    """x + mul*y"""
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
    """x*k where one of them is an int"""
    if isinstance(k, int):
        if isinstance(x, int): return x*k
        x, k = k, x
    if not isinstance(x, int): raise ProofFail("nonlinear")
    if x == 0: return 0
    return Lin(k.c*x, {v: t*x for v, t in k.a.items()})

class Sim:
    def __init__(self, m, k, maxloop=100000, thresh=3):
        self.T = parse(m); self.k = k; self.memo = {}
        self.L = [[0, INF]]; self.R = [[0, INF]]
        self.q = 0; self.d = 1; self.steps = 0; self.exact = True
        self.nmacro = 0; self.events = 0
        self.halted = False; self.nonhalt = None
        self.hist = {}; self.fail = {}; self.maxloop = maxloop; self.thresh = thresh
        self.maxruns = 4000; self.toowide = False
        self.rules = {}; self.nrules = 0; self.njumps = 0; self.proofcost = 0

    def trans(self, q, sym, d):
        key = (q, sym, d); r = self.memo.get(key)
        if r is not None: return r
        k = self.k; cells = [(sym >> (k-1-i)) & 1 for i in range(k)]
        pos = 0 if d == 1 else k-1; st = 0; seen = set()
        while True:
            s = (q, pos, tuple(cells))
            if s in seen: r = ("loop",); break
            seen.add(s)
            t = self.T[(q, cells[pos])]
            if t is None:
                ns = 0
                for c in cells: ns = ns*2 + c
                r = ("halt", st+1, ns); break
            cells[pos] = t[0]; pos += t[1]; q = t[2]; st += 1
            if pos < 0 or pos >= k:
                ns = 0
                for c in cells: ns = ns*2 + c
                r = ("ok", ns, q, 1 if pos >= k else -1, st); break
        self.memo[key] = r; return r

    # ---------------- engine shared by the real run and the proofs ----------------
    def need(self, e, lo, mins):
        """prove e >= lo (raising a variable's minimum if e is one variable plus a constant)"""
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
        """one macro step on st = [L, R, q, d]; returns steps (int/Lin) or raises/halts"""
        L, R, q, d = st
        stack, other = (R, L) if d == 1 else (L, R)
        top = stack[-1]; sym, cnt = top
        tr = self.trans(q, sym, d)
        if tr[0] != "ok":
            if mins is not None: raise ProofFail(tr[0])
            if tr[0] == "halt":
                self.halted = True
                if cnt != INF:
                    if cnt == 1: stack.pop()
                    else: top[1] = cnt - 1
                stack.append([tr[2], 1])
                return tr[1]
            self.nonhalt = "loop inside one block"; return 0
        _, ns, nq, nd, s = tr
        if nq == q and nd == d:
            if cnt == INF:
                if mins is not None: raise ProofFail("inf")
                self.nonhalt = "runs off into the blank tape"; return 0
            stack.pop()
            o = other[-1]
            if o[0] == ns:
                if o[1] != INF: o[1] = ladd(o[1], cnt)
            else: other.append([ns, cnt])
            return lmul(cnt, s)
        if cnt != INF:
            if isinstance(cnt, int):
                if cnt == 1: stack.pop()
                else: top[1] = cnt - 1
            else:
                self.need(cnt, 2, mins)
                top[1] = ladd(cnt, -1)
        tgt = other if nd == d else stack
        o = tgt[-1]
        if o[0] == ns:
            if o[1] != INF: o[1] = ladd(o[1], 1)
        else: tgt.append([ns, 1])
        st[2] = nq; st[3] = nd
        return s

    def sig(self, st, mins):
        L, R, q, d = st; th = self.thresh
        def small(c):
            if c == INF: return 2
            if isinstance(c, int): return 1 if c < th else 0
            self.need(c, th, mins); return 0
        return (q, d, tuple(r[0] for r in L), tuple(r[0] for r in R),
                tuple(small(r[1]) for r in L), tuple(small(r[1]) for r in R))

    @staticmethod
    def varpos(st):
        out = []
        for si in (0, 1):
            for i, r in enumerate(st[si]): out.append((si, i))
        return out

    def apply(self, st, rule, mins):
        """apply a rule (shape already matched). Returns (ok, steps or None)."""
        rmins, deltas, rsteps, pos = rule
        xs = [st[si][i][1] for si, i in pos]
        concrete = all(isinstance(x, int) for x in xs)
        if concrete:
            for x, m in zip(xs, rmins):
                if x < m: return False, 0
        else:
            if mins is None: raise RuntimeError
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
            if mins is None:
                ok, s = self.apply(st, r, None)
                if ok: return True, s
            else:
                # in a proof: only try a rule whose minimums can be met
                try:
                    m2 = list(mins); c2 = [st[0][:], st[1][:]]
                    ok, s = self.apply(st, r, mins)
                    if ok: return True, s
                except ProofFail:
                    raise
        return False, 0

    # ---------------- proof ----------------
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
        # small counts must be unchanged
        for si, side in ((0, self.L), (1, self.R)):
            for i, (s, c) in enumerate(side):
                if c == INF or c < th:
                    if st[si][i][1] != c: raise ProofFail("const")
        if exact:
            if isinstance(steps, int): rs = (steps, {})
            else: rs = (steps.c, dict(steps.a))
        else: rs = None
        return (mins, deltas, rs, pos)

    # ---------------- main loop ----------------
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
        return sum(bin(s).count("1")*c for s, c in self.L + self.R if c != INF)

    def tape_str(self, maxlen=400):
        w = lambda s: format(s, "0%db" % self.k)
        def c(x): return str(x) if x < 10**12 else mag(x)
        l = " ".join("%s^%s" % (w(s), c(n)) for s, n in self.L[1:])
        r = " ".join("%s^%s" % (w(s), c(n)) for s, n in reversed(self.R[1:]))
        mid = (" %s> " if self.d == 1 else " <%s ") % "ABCDEFGH"[self.q]
        s = l + mid + r
        return s if len(s) <= maxlen else s[:maxlen//2] + " ... " + s[-maxlen//2:]

def mag(n):
    if n < 10**4000: return "10^%d" % (len(str(n))-1)
    return "10^%d" % int(n.bit_length()*0.30103)

def maxcount(s):
    return max([c for c in [r[1] for r in s.L + s.R] if c != INF] + [0])

if __name__ == "__main__":
    m = sys.argv[1]; k = int(sys.argv[2]); sec = float(sys.argv[3])
    s = Sim(m, k); t0 = time.time()
    while not s.halted and s.nonhalt is None and time.time() - t0 < sec:
        s.run(max_time=min(10, sec - (time.time()-t0)))
        print("%.0fs macro %d steps%s %s maxcount %s runs %d rules %d jumps %d" % (time.time()-t0, s.nmacro, "" if s.exact else ">=", mag(s.steps), mag(maxcount(s)), len(s.L)+len(s.R), s.nrules, s.njumps), flush=True)
    print("HALT" if s.halted else (s.nonhalt or "no decision"), "steps%s" % ("" if s.exact else ">="), mag(s.steps))
    print(s.tape_str())
