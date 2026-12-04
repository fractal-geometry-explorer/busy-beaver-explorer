"""Separation screen for nonlinear invariants of the counter programs in maps.py.

An inductive invariant I that proves a map never halts must contain every point of the orbit from the start and no
point from which the map reaches a halting case (the halting basin).  So a template family can only work if some
member separates the two point sets.  This script samples both sets exactly and asks, per template, whether a
separator exists:

  orbit   the first points of the orbit from the start (exact integers).
  basin   points that reach a halting case, found two ways and both checked by running them forward to the halt:
          every point of a small box run forward (memoised), and a backward search from halting points at many
          scales (preimages under each rule, solved by Z3).

Templates (per residue class: the invariant is the union over classes c of {v in c : g_c(v) >= 0}):

  poly d M   g_c is a polynomial of degree <= d in the variables; classes are the residues of all variables mod M.
  log d M    g_c is a polynomial of degree <= d in log(1 + v_i); same classes.

For a class, "no separator" is shown by a certificate: nonnegative weights, not all zero on either side, with
sum_p lam_p phi(p) = sum_b mu_b phi(b) for the feature vectors phi.  Then for any g in the template, sum lam g(p) =
sum mu g(b), which is impossible if g >= 0 on the orbit points and g < 0 on the basin points.  For polynomial
templates the certificate is re-solved and checked in exact rational arithmetic; for log templates it is checked in
floating point only.  A class where the LP finds no certificate has a separator on these samples (not yet an
invariant: inductiveness is a separate question, see `induct`).

usage: python3 nonlin.py screen NAME [--orbit N] [--box B] [--depth D] [--dmax 4] [--mods 1,2,3,4,6,12]
       python3 nonlin.py list
"""
import sys, itertools, math, random, argparse
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from z3 import *
from maps import M as MAPS

# states outside these sets are not states of the machine's map (for example a flag variable other than 0/1); they
# are left out of the box and of the backward search
DOMAIN = {
    '1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD': lambda p: p[2] in (0, 1),
    '1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE': lambda p: p[2] in (0, 1),
}

# ---------- compile z3 guard/target expressions to python ----------
def compile_expr(e, vars_):
    idx = {str(v): i for i, v in enumerate(vars_)}
    def c(e):
        if is_int_value(e):
            k = e.as_long(); return lambda v: k
        if is_true(e): return lambda v: True
        if is_false(e): return lambda v: False
        if is_const(e) and str(e) in idx:
            i = idx[str(e)]; return lambda v: v[i]
        k = e.decl().kind(); a = [c(x) for x in e.children()]
        if k == Z3_OP_ADD: return lambda v: sum(f(v) for f in a)
        if k == Z3_OP_SUB: return lambda v: a[0](v) - sum(f(v) for f in a[1:])
        if k == Z3_OP_MUL:
            def mul(v):
                r = 1
                for f in a: r *= f(v)
                return r
            return mul
        if k == Z3_OP_UMINUS: return lambda v: -a[0](v)
        if k == Z3_OP_IDIV:
            def dv(v):
                p, q = a[0](v), a[1](v)
                return p // q if q > 0 else -(p // -q)
            return dv
        if k == Z3_OP_MOD: return lambda v: a[0](v) % abs(a[1](v))
        if k == Z3_OP_EQ: return lambda v: a[0](v) == a[1](v)
        if k == Z3_OP_DISTINCT: return lambda v: a[0](v) != a[1](v)
        if k == Z3_OP_LE: return lambda v: a[0](v) <= a[1](v)
        if k == Z3_OP_LT: return lambda v: a[0](v) < a[1](v)
        if k == Z3_OP_GE: return lambda v: a[0](v) >= a[1](v)
        if k == Z3_OP_GT: return lambda v: a[0](v) > a[1](v)
        if k == Z3_OP_AND: return lambda v: all(f(v) for f in a)
        if k == Z3_OP_OR: return lambda v: any(f(v) for f in a)
        if k == Z3_OP_NOT: return lambda v: not a[0](v)
        if k == Z3_OP_ITE: return lambda v: a[1](v) if a[0](v) else a[2](v)
        raise ValueError('unsupported op %s' % e)
    return c(e)


class Prog:
    def __init__(self, name):
        self.name = name
        self.n, self.start, rules = MAPS[name]
        self.v = [Int('x%d' % i) for i in range(self.n)]
        self.R = rules(self.v)
        self.dom = DOMAIN.get(name, lambda p: True)
        self.cr = []
        for g, t in self.R:
            cg = compile_expr(simplify(g), self.v)
            ct = None if t == 'halt' else [compile_expr(simplify(e if is_expr(e) else IntVal(e)), self.v) for e in t]
            self.cr.append((cg, ct))

    def step(self, p):
        """next point, or None at a halting case.  Rules are checked to be exclusive."""
        hit = [i for i, (g, _) in enumerate(self.cr) if g(p)]
        assert len(hit) == 1, (self.name, p, hit)
        t = self.cr[hit[0]][1]
        return None if t is None else tuple(f(p) for f in t)

    def rule_of(self, p):
        return next(i for i, (g, _) in enumerate(self.cr) if g(p))

    def orbit(self, steps, cap, keep=6000):
        """orbit points: every point where the rule applied changes (and its neighbours), plus an even subsample of
        the rest, until `steps` steps or a coordinate above cap; at most about `keep` points."""
        p, pts, last = tuple(self.start), [], None
        allp = []
        for _ in range(steps):
            if p is None or max(abs(c) for c in p) > cap: break
            r = self.rule_of(p)
            allp.append((p, r != last)); last = r
            p = self.step(p)
        imp = [i for i, (_, ch) in enumerate(allp) if ch]
        sel = set()
        for i in imp: sel.update((i - 1, i, i + 1))
        sel = {i for i in sel if 0 <= i < len(allp)}
        if len(sel) > keep: sel = set(sorted(sel)[:keep])
        rest = keep - len(sel)
        if rest > 0 and len(allp) > 0:
            stride = max(1, len(allp) // rest); sel.update(range(0, len(allp), stride))
        return [allp[i][0] for i in sorted(sel)]

    def halts_within(self, p, T, memo):
        path = []
        for _ in range(T):
            if p in memo:
                r = memo[p]; break
            path.append(p)
            q = self.step(p)
            if q is None: r = True; break
            p = q
        else: r = None
        for x in path:
            if r is not None or x not in memo: memo[x] = r
        return r

    def basin_box(self, B, T):
        """points of [0,B)^n (variables with a small range cut by the map's own guards) that halt within T steps."""
        memo, out = {}, []
        for p in itertools.product(range(B), repeat=self.n):
            if not self.dom(p): continue
            try:
                if self.halts_within(p, T, memo): out.append(p)
            except AssertionError:
                continue
        return out

    def preimages(self, q, K):
        out = []
        for g, t in self.R:
            if t == 'halt': continue
            s = Solver(); s.set('timeout', 2000)
            s.add(g, *[x >= 0 for x in self.v], *[e == c for e, c in zip(t, q)])
            for _ in range(K):
                if s.check() != sat: break
                mdl = s.model(); p = tuple(mdl.eval(x, model_completion=True).as_long() for x in self.v)
                out.append(p); s.add(Or([x != c for x, c in zip(self.v, p)]))
        return out

    def halt_seeds(self, scales, per):
        out = []
        for g, t in self.R:
            if t != 'halt': continue
            for lo in scales:
                s = Solver(); s.set('timeout', 2000)
                s.add(g, *[x >= 0 for x in self.v], Sum(self.v) >= lo, Sum(self.v) <= 4 * lo + 10)
                for _ in range(per):
                    # random pivot to spread the samples
                    s.push(); piv = random.randrange(self.n); s.add(self.v[piv] >= random.randrange(lo + 1))
                    r = s.check()
                    if r == sat:
                        mdl = s.model(); p = tuple(mdl.eval(x, model_completion=True).as_long() for x in self.v)
                        if self.dom(p): out.append(p)
                    s.pop()
                    if r == sat: s.add(Or([x != c for x, c in zip(self.v, p)]))
        return out

    def basin_back(self, seeds, depth, K, cap):
        seen = set(seeds); front = list(seeds)
        for _ in range(depth):
            nxt = []
            for q in front:
                for p in self.preimages(q, K):
                    if p not in seen and max(p) <= cap and self.dom(p):
                        seen.add(p); nxt.append(p)
            random.shuffle(nxt); front = nxt[:self.front]
            if not front: break
        return list(seen)


# ---------- templates ----------
def monos(n, d):
    return [e for e in itertools.product(range(d + 1), repeat=n) if sum(e) <= d]

def feat_poly(p, ex):
    return [math.prod(c ** k for c, k in zip(p, e)) for e in ex]

def feat_log(p, ex):
    l = [math.log1p(c) if c >= 0 else -math.log1p(-c) for c in p]
    return [math.prod(c ** k for c, k in zip(l, e)) for e in ex]

def normed(F):
    A = []
    for f in F:
        s = max(abs(x) for x in f) or 1
        A.append([float(Fraction(x) / s) if isinstance(x, int) else x / s for x in f])
    return np.array(A)

def cert_lp(P, Q, cost=None):
    """weights lam on P rows, mu on Q rows, sums 1 each, lam P = mu Q.  Returns (lam, mu) or None."""
    k = P.shape[1]
    Aeq = np.zeros((k + 2, len(P) + len(Q)))
    Aeq[:k, :len(P)] = P.T; Aeq[:k, len(P):] = -Q.T
    Aeq[k, :len(P)] = 1; Aeq[k + 1, len(P):] = 1
    beq = np.zeros(k + 2); beq[k] = beq[k + 1] = 1
    r = linprog(np.zeros(len(P) + len(Q)) if cost is None else cost, A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
    if r.status != 0: return None
    return r.x[:len(P)], r.x[len(P):]

def exact_feasible(A, b):
    """phase-1 simplex (Bland's rule) in rationals: is there x >= 0 with A x = b?  Returns x or None."""
    m, n = len(A), len(A[0])
    A = [r[:] for r in A]; b = b[:]
    for i in range(m):
        if b[i] < 0: A[i] = [-x for x in A[i]]; b[i] = -b[i]
    # tableau with artificials n..n+m-1
    T = [A[i] + [Fraction(int(i == j)) for j in range(m)] + [b[i]] for i in range(m)]
    basis = list(range(n, n + m))
    obj = [-sum(T[i][j] for i in range(m)) for j in range(n)] + [Fraction(0)] * m + [-sum(b)]
    while True:
        e = next((j for j in range(n + m) if obj[j] < 0), None)
        if e is None: break
        rows = [(T[i][-1] / T[i][e], basis[i], i) for i in range(m) if T[i][e] > 0]
        if not rows: return None
        _, _, r = min(rows)
        pv = T[r][e]; T[r] = [x / pv for x in T[r]]
        for i in range(m):
            if i != r and T[i][e] != 0:
                f = T[i][e]; T[i] = [x - f * y for x, y in zip(T[i], T[r])]
        f = obj[e]; obj = [x - f * y for x, y in zip(obj, T[r])]
        basis[r] = e
    if obj[-1] != 0: return None
    x = [Fraction(0)] * n
    for i, bi in enumerate(basis):
        if bi < n: x[bi] = T[i][-1]
        elif T[i][-1] != 0: return None
    return x


def exact_check(FP, FQ, lam, mu):
    """on the support of the float certificate, find in rationals lam', mu' >= 0, each side summing to 1, with
    sum lam' FP = sum mu' FQ exactly, and verify it.  Returns True if verified."""
    sp = [i for i, x in enumerate(lam) if x > 0]; sq = [i for i, x in enumerate(mu) if x > 0]
    k = len(FP[0])
    A = [[Fraction(FP[i][r]) for i in sp] + [-Fraction(FQ[j][r]) for j in sq] for r in range(k)]
    A.append([Fraction(1)] * len(sp) + [Fraction(0)] * len(sq))
    A.append([Fraction(0)] * len(sp) + [Fraction(1)] * len(sq))
    b = [Fraction(0)] * k + [Fraction(1), Fraction(1)]
    x = exact_feasible(A, b)
    if x is None: return False
    L = x[:len(sp)]; U = x[len(sp):]
    assert all(v >= 0 for v in x) and sum(L) == 1 and sum(U) == 1
    for r in range(k):
        assert sum(l * FP[i][r] for l, i in zip(L, sp)) == sum(u * FQ[j][r] for u, j in zip(U, sq))
    return True


def classify(pts, Mo, bounded):
    out = {}
    for p in pts:
        key = tuple(c if b else c % Mo for c, b in zip(p, bounded))
        out.setdefault(key, []).append(p)
    return out


def screen(prog, orbit, basin, kind, d, Mo, bounded, exact=True):
    """returns (separable_on_samples, list of certified classes, classes with no basin or orbit points)"""
    ex = monos(prog.n, d)
    feat = feat_poly if kind == 'poly' else feat_log
    co, cb = classify(orbit, Mo, bounded), classify(basin, Mo, bounded)
    certified, failed_exact = [], []
    for key in sorted(set(co) & set(cb)):
        FP = [feat(p, ex) for p in co[key]]; FQ = [feat(p, ex) for p in cb[key]]
        P = normed(FP); Q = normed(FQ)
        r = cert_lp(P, Q)
        if r is None: continue
        lam, mu = r
        if kind == 'poly' and exact:
            # the float vertex gives the support; re-solve exactly on it.  If that fails (a near-certificate within
            # float tolerance), try other vertices found with random costs.
            ok, tries = exact_check(FP, FQ, lam, mu), 0
            rng = np.random.default_rng(len(FP) * 7919 + len(FQ))
            while not ok and tries < 6 and r is not None:
                tries += 1
                r = cert_lp(P, Q, rng.random(len(FP) + len(FQ)))
                if r is not None: ok = exact_check(FP, FQ, *r)
            (certified if ok else failed_exact).append(key)
        else:
            resid = np.abs(lam @ P - mu @ Q).max()
            (certified if resid < 1e-9 else failed_exact).append(key)
    return certified, failed_exact, sorted(set(co) & set(cb))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd'); ap.add_argument('name', nargs='?')
    ap.add_argument('--orbit', type=int, default=20000); ap.add_argument('--cap', type=float, default=1e30)
    ap.add_argument('--box', type=int, default=60); ap.add_argument('--T', type=int, default=2000)
    ap.add_argument('--depth', type=int, default=12); ap.add_argument('--K', type=int, default=3)
    ap.add_argument('--dmax', type=int, default=4); ap.add_argument('--mods', default='1,2,3,4,6,12')
    ap.add_argument('--bounded', default='', help='comma list of variable indices kept exact in the class key')
    ap.add_argument('--seed', type=int, default=1); ap.add_argument('--keep', type=int, default=6000); ap.add_argument('--front', type=int, default=400); ap.add_argument('--per', type=int, default=12)
    a = ap.parse_args()
    if a.cmd == 'list':
        for k in MAPS: print(MAPS[k][0], k)
        return
    random.seed(a.seed)
    prog = Prog(a.name); prog.front = a.front
    orbit = prog.orbit(a.orbit, a.cap, a.keep)
    bb = prog.basin_box(a.box, a.T) if prog.n <= 3 else []
    seeds = prog.halt_seeds([10 ** e for e in range(1, 13)], a.per)
    back = prog.basin_back(seeds + bb[:200], a.depth, a.K, a.cap)
    # every basin point is checked forward to a halt
    memo = {}
    basin = sorted(set(bb) | {p for p in back if prog.halts_within(p, 10 ** 6, memo)})
    assert not (set(orbit) & set(basin)), 'orbit meets basin: the map halts'
    bounded = [int(i) for i in a.bounded.split(',') if i != '']
    bounded = [i in bounded for i in range(prog.n)]
    print('%s: orbit %d points (max %.3g), basin %d points (box %d, backward %d, max %.3g)' % (
        a.name, len(orbit), max(max(p) for p in orbit), len(basin), len(bb), len(back), max(max(p) for p in basin)))
    for kind in ('poly', 'log'):
        for Mo in [int(x) for x in a.mods.split(',')]:
            row = []
            for d in range(1, a.dmax + 1):
                cert, fx, shared = screen(prog, orbit, basin, kind, d, Mo, bounded)
                row.append('d%d:%s' % (d, 'NO(%d/%d)' % (len(cert), len(shared)) if cert else
                                       ('sep' + ('?%d' % len(fx) if fx else ''))))
            print('  %-4s mod %-2d  %s' % (kind, Mo, '  '.join(row)), flush=True)


if __name__ == '__main__':
    main()
