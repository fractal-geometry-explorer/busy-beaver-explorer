"""New linear atoms by Farkas' lemma, solved by Z3 (the step that generalises budgetlp's one potential).

Given the invariant I found by the fixpoint engine (which still contains bad states), look for K new atoms

    A_k(x) = d_k.x + c_k[location, class] >= 0          d_k integer in [-B, B], one constant per class,

such that I and A_1..A_K together are inductive and exclude every bad region. Each requirement is an
implication between linear constraints once the classes of the source and target state are fixed:

    rows of I at the source class, linear part of the guard, A_j(x) >= 0 (j = 1..K)   ==>   A_k(x') >= 0.

Farkas: it holds if A_k(x') = l_0 + sum l_i row_i + sum m_j A_j(x) with multipliers >= 0. The l are real
unknowns; the m_j multiply unknown coefficients, so they are restricted to a small set (`mus`, default 0 or 1)
and the product is written with if-then-else. That keeps the whole problem linear arithmetic with a boolean
choice per (implication, atom), which Z3 solves directly. budgetlp's rule mode is the case K = 1.

Integer variables are relaxed to rationals (sound). Division and remainder by constants are linearised with a
fresh quotient variable (0 <= e - m*w <= m - 1); guard parts that are not linear are dropped from the premise
(sound, possibly incomplete). Every sample state from the runs must satisfy the atoms, which prunes the search.
The answer is handed back to the engine and re-checked there; nothing is trusted from this file.
"""
import itertools
from fractions import Fraction

import z3


class Linz:
    """Linear forms {name: coeff, 1: const} from Z3 terms; div/mod by positive constants get quotient variables."""

    def __init__(self):
        self.side = []       # rows >= 0 that hold by definition of the quotient variables
        self.q = {}          # (term id, m) -> name
        self.keep = []

    def quot(self, e, m):
        k = (e.get_id(), m)
        if k not in self.q:
            a = self.lin(e)
            if a is None:
                return None
            w = "_q%d" % len(self.q)
            self.q[k] = (w, a)
            self.keep.append(e)
            lo = dict(a)
            lo[w] = lo.get(w, 0) - m                 # e - m w >= 0
            hi = {x: -c for x, c in lo.items()}
            hi[1] = hi.get(1, 0) + m - 1             # m - 1 - (e - m w) >= 0
            self.side += [lo, hi]
        return self.q[k]

    def lin(self, e):
        k = e.decl().kind()
        if z3.is_int_value(e):
            return {1: e.as_long()}
        if k == z3.Z3_OP_UNINTERPRETED and not e.children():
            return {e.decl().name(): 1}
        if k in (z3.Z3_OP_IDIV, z3.Z3_OP_MOD) and z3.is_int_value(e.arg(1)) and e.arg(1).as_long() > 0:
            m = e.arg(1).as_long()
            r = self.quot(e.arg(0), m)
            if r is None:
                return None
            w, a = r
            if k == z3.Z3_OP_IDIV:
                return {w: 1}
            out = dict(a)
            out[w] = out.get(w, 0) - m
            return out
        ch = [self.lin(c) for c in e.children()]
        if any(c is None for c in ch):
            return None
        if k == z3.Z3_OP_ADD:
            return add(*ch)
        if k == z3.Z3_OP_SUB:
            return add(ch[0], *[scale(c, -1) for c in ch[1:]])
        if k == z3.Z3_OP_UMINUS:
            return scale(ch[0], -1)
        if k == z3.Z3_OP_MUL and len(ch) == 2:
            for a, b in (ch, ch[::-1]):
                if set(a) <= {1}:
                    return scale(b, a.get(1, 0))
        return None

    def rows(self, f):
        """Rows >= 0 implied by the boolean term f (top-level conjuncts that are linear comparisons)."""
        k = f.decl().kind()
        if k == z3.Z3_OP_AND:
            return [r for c in f.children() for r in self.rows(c)]
        if k in (z3.Z3_OP_LE, z3.Z3_OP_GE, z3.Z3_OP_LT, z3.Z3_OP_GT, z3.Z3_OP_EQ) and z3.is_int(f.arg(0)):
            a, b = self.lin(f.arg(0)), self.lin(f.arg(1))
            if a is None or b is None:
                return []
            d = add(a, scale(b, -1))
            if k == z3.Z3_OP_GE:
                return [d]
            if k == z3.Z3_OP_LE:
                return [scale(d, -1)]
            if k == z3.Z3_OP_GT:
                return [add(d, {1: -1})]
            if k == z3.Z3_OP_LT:
                return [add(scale(d, -1), {1: -1})]
            return [d, scale(d, -1)]
        return []


def add(*xs):
    r = {}
    for x in xs:
        for k, c in x.items():
            r[k] = r.get(k, 0) + c
    return r


def scale(x, s):
    return {k: c * s for k, c in x.items()}


def instances(P, I):
    """Linear implications to satisfy: ('keep', premise rows, update {var: form}, src class, dst class, tag),
    ('bad', premise rows, class, tag), ('start', premise rows, class, tag). A class is (loc, key)."""
    Xp = {v: z3.Int(v + "'") for v in P.vars}
    out = []

    def lz(e):
        return z3.Sum([c * (P.X[v]) for v, c in e.items()]) if e else z3.IntVal(0)

    def class_f(loc, k, X):
        g = I.key_z3(k, X)
        g += [z3.Sum([c * X[v] for v, c in d.items()]) + c0 >= 0
              for d, c0 in zip(I.dirs, I.cls[loc][k]) if c0 is not None]
        for (e, m), R in zip(I.rterms, I.res[loc]):
            if len(R) < m:
                g.append(z3.Or([z3.Sum([c * X[v] for v, c in e.items()]) % m == r for r in sorted(R)]))
        return g

    def class_rows(L, loc, k):
        rows = [add(dict(d), {1: c0}) for d, c0 in zip(I.dirs, I.cls[loc][k]) if c0 is not None]
        for it, r in zip(I.key, k):
            e = it[0]
            if it[1] == "cap":
                if r < 0:
                    rows.append(add(scale(e, -1), {1: -1}))
                elif r == it[2]:
                    rows.append(add(dict(e), {1: -r}))
                else:
                    rows += [add(dict(e), {1: -r}), add(scale(e, -1), {1: r})]
                continue
            w, a = L.quot(lz(e), it[1])           # e = m*w + r with the quotient variable of e
            eq = add(a, {w: -it[1], 1: -r})
            rows += [eq, scale(eq, -1)]
        return rows

    def sat(*fs):
        s = z3.Solver()
        s.add(*fs)
        return s.check() == z3.sat

    for t in P.trans:
        step = [t.guard] + P.assumed(t.src) + [Xp[v] == t.update.get(v, P.X[v]) for v in P.vars]
        for k in I.cls[t.src]:
            src = class_f(t.src, k, P.X)
            if not sat(*src, *step):
                continue
            for k2 in I.cls[t.dst]:
                dk = I.key_z3(k2, Xp)
                if I.key and not sat(*src, *step, *dk):
                    continue
                L = Linz()
                rows = class_rows(L, t.src, k) + L.rows(t.guard)
                for a in P.assumed(t.src):
                    rows += L.rows(a)
                up = {}
                ok = True
                for v in P.vars:
                    up[v] = L.lin(t.update[v]) if v in t.update else {v: 1}
                    ok &= up[v] is not None
                if not ok:
                    raise ValueError("update of %s is not linear" % t.name)
                out.append(("keep", rows + L.side, up, (t.src, k), (t.dst, k2), "%s %s->%s" % (t.name, k, k2)))
    for name, loc, c in P.bads:
        for k in I.cls[loc]:
            if not sat(*class_f(loc, k, P.X), c, *P.assumed(loc)):
                continue
            L = Linz()
            rows = class_rows(L, loc, k) + L.rows(c)
            for a in P.assumed(loc):
                rows += L.rows(a)
            out.append(("bad", rows + L.side, None, (loc, k), None, "%s %s" % (name, k)))
    for loc, pt, c in P.inits:
        if pt is not None:
            continue
        for k in I.cls[loc]:
            if not sat(*class_f(loc, k, P.X), c, *P.assumed(loc)):
                continue
            L = Linz()
            rows = class_rows(L, loc, k) + L.rows(c)
            out.append(("start", rows + L.side, None, (loc, k), None, "start %s" % (k,)))
    return out


def solve(P, I, insts, samples, K=1, B=3, mus=(0, 1), fixed=None, timeout=60000):
    """Returns [(direction, {class: constant})] for K atoms, or None."""
    s = z3.Solver()
    s.set("timeout", timeout)
    D = [{v: z3.Int("d%d_%s" % (k, v)) for v in P.vars} for k in range(K)]
    C = {}
    cnt = [0]

    def c(k, cls):
        if (k, cls) not in C:
            C[(k, cls)] = z3.Int("c%d_%d" % (k, len(C)))
        return C[(k, cls)]

    def fresh(nm):
        cnt[0] += 1
        return z3.Real("%s%d" % (nm, cnt[0]))

    for k in range(K):
        for v in P.vars:
            s.add(D[k][v] >= -B, D[k][v] <= B)
            if fixed and v in fixed:
                s.add(D[k][v] == fixed[v])
        if k:
            s.add(z3.Or([D[k - 1][v] != D[k][v] for v in P.vars]))
    seen = set()
    for loc, pt in samples:
        key = (loc, tuple(pt[v] for v in P.vars))
        if key in seen:
            continue
        seen.add(key)
        cl = (loc, I.keyof(pt))
        for k in range(K):
            s.add(z3.Sum([pt[v] * D[k][v] for v in P.vars]) + c(k, cl) >= 0)

    def combo(rows, src, target, tconst):
        """target (name -> Z3 term) + tconst == l0 + sum l_i rows_i + sum mu_j A_j(src); returns constraints.
        With src None no A_j is used."""
        names = set(target)
        for r in rows:
            names |= set(r)
        names.discard(1)
        if src is not None:
            names |= set(P.vars)
        lam = [fresh("l") for _ in rows]
        cons = [l >= 0 for l in lam]
        mu = []
        if src is not None:
            for j in range(K):
                m = fresh("m")
                cons.append(z3.Or([m == x for x in mus]))
                mu.append(m)
        l0 = fresh("z")
        cons.append(l0 >= 0)
        for y in names:
            rhs = z3.Sum([lam[i] * r[y] for i, r in enumerate(rows) if r.get(y)] + [z3.RealVal(0)])
            if src is not None and y in D[0]:
                for j in range(K):
                    rhs = rhs + z3.Sum([z3.If(mu[j] == x, x * z3.ToReal(D[j][y]), 0) for x in mus if x])
            cons.append(target.get(y, z3.RealVal(0)) == rhs)
        rhs = l0 + z3.Sum([lam[i] * r[1] for i, r in enumerate(rows) if r.get(1)] + [z3.RealVal(0)])
        if src is not None:
            for j in range(K):
                rhs = rhs + z3.Sum([z3.If(mu[j] == x, x * z3.ToReal(c(j, src)), 0) for x in mus if x])
        cons.append(tconst == rhs)
        return cons, mu

    for kind, rows, up, src, dst, tag in insts:
        if kind == "keep":
            for k in range(K):
                target, const = {}, z3.ToReal(c(k, dst))
                for v in P.vars:
                    for y, co in up[v].items():
                        if y == 1:
                            const = const + co * z3.ToReal(D[k][v])
                        else:
                            target[y] = target.get(y, z3.RealVal(0)) + co * z3.ToReal(D[k][v])
                cons, _ = combo(rows, src, target, const)
                s.add(*cons)
        elif kind == "start":
            for k in range(K):
                cons, _ = combo(rows, None, {v: z3.ToReal(D[k][v]) for v in P.vars}, z3.ToReal(c(k, src)))
                s.add(*cons)
        else:  # bad: rows and the atoms are contradictory:  -delta = l0 + sum l rows + sum mu A,  delta > 0
            delta = fresh("e")
            cons, mu = combo(rows, src, {}, -delta)
            s.add(delta > 0, z3.Or([m > 0 for m in mu]), *cons)
    r = s.check()
    if r == z3.unknown:
        return "unknown"
    if r != z3.sat:
        return None
    m = s.model()
    out = []
    for k in range(K):
        d = {v: m.eval(D[k][v], model_completion=True).as_long() for v in P.vars}
        d = {v: x for v, x in d.items() if x}
        cs = {cl: m.eval(z, model_completion=True).as_long() for (kk, cl), z in C.items() if kk == k}
        out.append((d, cs))
    return out


def search(P, I, samples, Kmax=2, Bmax=3, mus=(0, 1), fixed=None, time_limit=60, say=None):
    """Smallest (K, B) first, within time_limit seconds in total. Returns (atoms, (K, B)) or (None, why)."""
    import time
    t0 = time.time()
    insts = instances(P, I)
    if say:
        say("  farkas: %d linear implications (%d keep, %d bad)" % (
            len(insts), sum(1 for i in insts if i[0] == "keep"), sum(1 for i in insts if i[0] == "bad")))
    for K in range(1, Kmax + 1):
        for B in range(1, Bmax + 1):
            left = time_limit - (time.time() - t0)
            if left < 1:
                return None, "time limit before K=%d, B=%d" % (K, B)
            r = solve(P, I, insts, samples, K, B, mus, fixed, int(left * 1000))
            if r == "unknown":
                return None, "time limit at K=%d, B=%d" % (K, B)
            if r is not None:
                return r, (K, B)
    return None, "none up to K=%d, B=%d" % (Kmax, Bmax)
