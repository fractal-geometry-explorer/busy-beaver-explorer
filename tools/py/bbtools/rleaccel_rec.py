"""rleaccel with recursive (level-2+) cycle rules, after the proof system of Shawn Ligocki's Quick_Sim.

tools/py/bbtools/rleaccel.py proves a one-cycle rule by replaying the cycle with plain macro steps, and forgets
every past shape whenever a rule is applied.  So a cycle that itself contains a jump (an inner rule applied k times,
k depending on a run length) is never proved: the outer counter is walked one inner jump at a time.

Here:
  * past shapes are kept when a rule is applied (a rule application counts as one macro step, as in Quick_Sim);
  * the symbolic replay of a cycle may apply an already proved rule to symbolic run lengths: the jump count k is
    then an expression (exactly one shrinking run, shrinking by 1 per cycle, so k = x - min + 1 is linear), the other
    lengths change by k*delta, and the steps by the sum of the inner rule's step polynomial over the k cycles
    (Faulhaber sums);
  * step counts are polynomials (exact rational coefficients, integral at integer points), so rules of rules of
    rules work the same way;
  * a rule is used concretely only when its minimums hold, exactly as before, and the step count of k cycles is the
    exact sum of its step polynomial;
  * residue splits: an inner rule that shrinks a run by m > 1 per cycle (a halving or thirding step) applies
    to a symbolic length x only k = (x - min) // m + 1 times, which is not linear in x.  The proof is then redone
    with the variable written as x = m*w + r, r the residue of the current concrete length, so k is linear in w and
    the remainder left is a constant.  The resulting rule carries the condition x = r (mod m) (rule[7], one
    (mod, r) per variable), its minimums and step polynomial are stated in x itself (rational coefficients,
    integral on the residue class), and it is applied only to lengths in that class.  A rule whose cycle moves a
    split length by a non-multiple of its modulus is applied one cycle at a time;
  * affine (multiplying) rules, as in Quick_Sim: when the replayed cycle ends with each counted length a linear
    combination x_v' = sum_u M[v][u] x_u + b_v with nonnegative integer coefficients (e.g. x -> 4x + 15, or a length
    reset to a constant), the rule is kept if every length provably stays at or above its minimum: the counters
    (x -> x - c) fix the number of cycles k, every other row is least at the minimums.  k cycles are taken at once by
    a power of the matrix that maps the monomials of degree <= deg P (P the step polynomial) one cycle forward, with an
    accumulator for the steps, so the step count stays exact.  With no counter the rule repeats forever (a non-halt
    verdict).  A jump is cut short so that no length passes `bitcap` bits; when even one cycle would, the run stops
    with `overflow` set.  Inside a proof, an affine rule is used only when its counters are concrete numbers.
    By default (`affine="exp"`) only rules whose linear part grows exponentially (an eigenvalue other than 0 and 1)
    are kept: the polynomial ones (a length reset each cycle, or one length added to another) took the place of
    better additive rules and made several holdouts slower (`affine="all"` keeps them, `"off"` none).
    rleaccel_lean writes affine rules from a recorded run (record=True).
  * one-cycle Collatz rules: a split proof (x = m*w + r) whose cycle ends with the lengths affine in w but not
    of the additive form (x = 2w + 1 -> 3w + 4, x = 8w + 3 -> 27w + 24, x = 9w + 4 -> 16w + 13: the halving and
    tripling steps of the Collatz-like holdouts) is kept as a rule taken one cycle at a time (rule[9]: per length,
    the constant and the coefficients of the w's), only on lengths in its residue class, with its exact step
    polynomial; the residue of the result is not known in advance, so the next cycle matches the rules again.
    It is not used inside other proofs, and a recorded run proves none (`collatz=False` turns them off).
  * order splits (`ordsplit=True`, setting option `g`; off by default so that recorded schedules replay unchanged):
    when a proof fails, it is redone with every comparison the minimums cannot settle decided by the current concrete
    lengths, and each decision kept as a linear condition of the rule (sum a_u w_u + c >= 0): which of two runs an
    inner rule drains first (k = the smaller of two symbolic lengths), whether a length like x - y - 6 is still
    positive, whether an inner rule's minimums hold.  Lengths may then end with negative coefficients (x -> x - y - 6,
    y -> 2y + 7: one run pays for another that doubles, a "geometric drain").  Such a rule holds on the polyhedron its
    conditions cut out, is taken one cycle at a time (a cycle of many macro steps and inner jumps becomes one step),
    and is not used inside other proofs.
  * drain jumps (`drainjump=True`, setting option `j`, implies `g`): an order rule whose cycle is additive in its
    residue coordinates, or a geometric drain (x -> x - y - c while y -> 2y + d), is taken k cycles at once.  The
    homogeneous cycle matrix Gt must satisfy (Gt - I)^2 (Gt - 2I) = 0 (checked exactly), so every condition along the
    cycles is A*2^j + B*j + C, linear, convex or concave in j; k is the first cycle at which a condition (order
    conditions, minimums, new lengths >= 1) fails, found exactly, and the steps sum_{j<k} P(x_j) are summed in closed
    form.  Residue classes must be kept by the cycle itself.  `drain_check = True` redoes every jump one cycle at a
    time and compares.

usage: python3 tools/py/bbtools/rleaccel_rec.py MACHINE [K] [SECONDS] [--affine=exp|all|off] [--no-collatz] [--order] [--drain]
       (or --macro N for a fixed macro count)
       K with a trailing b (e.g. 2b) runs on the back-symbol macro machine (`rleaccel.BackMacro`, after Quick_Sim);
       bW (e.g. 2b2) carries W blocks behind the head instead of one, so a turn reaching W blocks back is one step;
       K = auto runs the best-mode driver `rleaccel_auto` (every block size, back window, motif tape and rule option
       from the blank tape by successive halving, then the winner, converted to another setting whenever it stalls)
       and prints the schedule that reproduces the run (`rleaccel_auto.py MACHINE --replay SCHEDULE --macro N`);
       K = probe only runs K = 1..6 with and without the back symbol for a quarter of SECONDS (or [PROBE] seconds:
       MACHINE probe SECONDS PROBE) and continues the one that got furthest; probe2 also probes the two-block window

Trust level: trusted computation (Python); tools/tests/test_rleaccel_rec.py compares tape, state and step count with
direct runs, and the same check was run on 59 holdouts at three block sizes up to 3*10^9 steps (372 comparisons, 93
of them after level-2 rules had been used, no mismatch).

Lean: `RecSim(..., record=True)` keeps each rule's replay, and `bbtools.rleaccel_lean` writes it as a Lean proof (one
cycle and k cycles, for all run lengths; level-2+ rules use the earlier rules' theorems).

Nothing is guessed: every rule is a symbolic execution of the macro machine in which each step is either a macro
step or an application of an earlier proved rule within its proved range.
"""
import sys
import os
from fractions import Fraction
from math import gcd

try:
    from .rleaccel import Sim, Lin, ProofFail, INF
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from rleaccel import Sim, Lin, ProofFail, INF  # noqa: E402

J = -1   # the summation index in polynomials
MAXMOD = 12   # largest modulus of a residue split


class NeedSplit(Exception):
    """raised inside a proof when an earlier rule would apply to a symbolic length only for some residues of a proof
    variable: the proof is redone with that variable split as v = mod * w + r"""

    def __init__(self, v, mod):
        super().__init__(v, mod)
        self.v = v
        self.mod = mod


def cond_ok(cond, xs):
    """does every concrete length satisfy its residue condition"""
    if cond:
        for v, (md, r) in enumerate(cond):
            if md > 1 and xs[v] % md != r:
                return False
    return True


def poly_at(P, xs):
    """P at the concrete lengths xs (an int or a Fraction)"""
    st = 0
    for key, c in P.t.items():
        for v in key:
            c = c * xs[v]
        st += c
    return st


def same_rule(a, b):
    """the same rule proved twice (constants compared only where the spec has no variable)"""
    if a[0] != b[0] or a[2:4] != b[2:4] or a[7:8] != b[7:8] or a[9:] != b[9:]:
        return False
    return all(ca == cb for sp, xa, xb in zip(a[0], a[1], b[1]) for v, ca, cb in zip(sp, xa, xb) if v is None)


def once_only(cond, deltas):
    """a rule whose cycle changes a split length by a non-multiple of its modulus holds for one cycle at a time"""
    return bool(cond) and any(md > 1 and deltas[v] % md for v, (md, r) in enumerate(cond))


class Poly:
    """sum of coef * prod(vars); keys are sorted tuples of variable ids (J = the summation index)"""
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = t or {}

    @staticmethod
    def of(x):
        if isinstance(x, Poly):
            return x
        if isinstance(x, (int, Fraction)):
            return Poly({(): Fraction(x)} if x else {})
        if isinstance(x, Lin):
            t = {(): Fraction(x.c)} if x.c else {}
            for v, a in x.a.items():
                if a:
                    t[(v,)] = Fraction(a)
            return Poly(t)
        raise TypeError(x)

    def __add__(self, o):
        o = Poly.of(o)
        t = dict(self.t)
        for k, c in o.t.items():
            n = t.get(k, 0) + c
            if n:
                t[k] = n
            else:
                t.pop(k, None)
        return Poly(t)

    def __mul__(self, o):
        o = Poly.of(o)
        t = {}
        for k1, c1 in self.t.items():
            for k2, c2 in o.t.items():
                k = tuple(sorted(k1 + k2))
                n = t.get(k, 0) + c1 * c2
                if n:
                    t[k] = n
                else:
                    t.pop(k, None)
        return Poly(t)

    __radd__ = __add__
    __rmul__ = __mul__

    def deg(self):
        return max((len(k) for k in self.t), default=0)

    def subst(self, m):
        """m: var -> Poly"""
        out = Poly()
        for k, c in self.t.items():
            term = Poly({(): c})
            for v in k:
                term = term * (m[v] if v in m else Poly({(v,): Fraction(1)}))
            out = out + term
        return out

    def by_power_of_J(self):
        out = {}
        for k, c in self.t.items():
            e = k.count(J)
            rest = tuple(v for v in k if v != J)
            out.setdefault(e, Poly())
            out[e] = out[e] + Poly({rest: c})
        return out

    def const(self):
        if any(k for k in self.t):
            return None
        c = self.t.get((), Fraction(0))
        return c

    def __repr__(self):
        return " + ".join("%s*%s" % (c, "*".join("x%d" % v if v >= 0 else "j" for v in k) or "1") for k, c in self.t.items()) or "0"


_faul = {}


def faulhaber(e):
    """coefficients a_i of S_e(k) = sum_{j=0}^{k-1} j^e = sum_i a_i k^i (Fractions)"""
    if e in _faul:
        return _faul[e]
    # solve by interpolation on k = 0..e+1
    pts = []
    s = 0
    for k in range(e + 2):
        pts.append((k, Fraction(s)))
        s += k ** e
    n = len(pts)
    # Lagrange -> monomial coefficients
    coef = [Fraction(0)] * n
    for i, (xi, yi) in enumerate(pts):
        num = [Fraction(1)]
        den = Fraction(1)
        for j2, (xj, _) in enumerate(pts):
            if j2 == i:
                continue
            num = [Fraction(0)] + num
            for t in range(len(num) - 1):
                num[t] -= xj * num[t + 1]
            den *= (xi - xj)
        for t in range(n):
            coef[t] += yi * num[t] / den
    _faul[e] = coef
    return coef


def sum_over_cycles(P, start, deltas, k):
    """sum_{j=0}^{k-1} P(x_v = start_v + j*deltas_v); start: v -> Poly, k: Poly (or int)"""
    m = {v: Poly.of(start[v]) + Poly({(J,): Fraction(deltas[v])}) * 1 if deltas[v] else Poly.of(start[v]) for v in start}
    Q = P.subst(m)
    k = Poly.of(k)
    total = Poly()
    kp = [Poly({(): Fraction(1)})]
    for e, coefP in sorted(Q.by_power_of_J().items()):
        a = faulhaber(e)
        S = Poly()
        for i, ai in enumerate(a):
            while len(kp) <= i:
                kp.append(kp[-1] * k)
            if ai:
                S = S + kp[i] * Poly({(): ai})
        total = total + coefP * S
    return total


AFF_MAX_BASIS = 40


def make_aff(rows, b, mins, P):
    """Affine (multiplying) rule data: one cycle maps x_v -> sum_u rows[v][u] * x_u + b[v] (nonnegative integer
    coefficients) and takes P(x) steps.  Iterating it is linear on the vector of monomials of degree <= deg P in the
    variables that do not just move by a constant (and the variables they depend on), plus an accumulator for the
    steps; that matrix A is built here, once.  Returns (rows, b, V, idx, A, D, counters, growth):
    V the variables in the basis, idx monomial -> position, D the common denominator of P (A is integral),
    counters the variables with rows[v] == {v: 1} and b[v] < 0 (they fix the number of cycles),
    growth an upper bound on the bits a value can gain per cycle."""
    import itertools
    from math import lcm
    nv = len(rows)
    V = set(v for v in range(nv) if rows[v] != {v: 1})
    for key in P.t:
        if any(v < 0 for v in key):
            raise ProofFail("J in steps")
        V.update(key)
    todo = list(V)
    while todo:
        v = todo.pop()
        for u in rows[v]:
            if u not in V:
                V.add(u)
                todo.append(u)
    V = sorted(V)
    d = max(P.deg(), 1)
    basis = [m for e in range(d + 1) for m in itertools.combinations_with_replacement(V, e)]
    if len(basis) + 1 > AFF_MAX_BASIS:
        raise ProofFail("affine basis too large")
    idx = {m: i for i, m in enumerate(basis)}
    N = len(basis) + 1
    D = 1
    for c in P.t.values():
        D = lcm(D, Fraction(c).denominator)
    rowp = {v: Poly({(u,): Fraction(a) for u, a in rows[v].items()}) + Poly.of(b[v]) for v in V}
    A = [[0] * N for _ in range(N)]
    for m, i in idx.items():
        img = Poly({(): Fraction(1)})
        for v in m:
            img = img * rowp[v]
        for key, c in img.t.items():
            assert c.denominator == 1
            A[i][idx[key]] = int(c)
    for key, c in P.t.items():
        A[N - 1][idx[key]] = int(c * D)
    A[N - 1][N - 1] = 1
    counters = [v for v in range(nv) if rows[v] == {v: 1} and b[v] < 0]
    s = max([sum(rows[v].values()) + abs(b[v]) for v in V] + [1])
    growth = 0 if all(sum(rows[v].values()) <= 1 for v in V) else s.bit_length()
    # exponential: the linear part M has an eigenvalue other than 0 and 1 (M^n (M - I)^n != 0)
    n = len(V)
    M = [[rows[v].get(u, 0) for u in V] for v in V]
    MI = [[M[i][j] - (i == j) for j in range(n)] for i in range(n)]
    Z = mat_mul(mat_pow(M, n), mat_pow(MI, n)) if n else []
    expo = any(any(r) for r in Z)
    return (rows, b, V, idx, A, D, counters, growth, expo)


def mat_mul(X, Y):
    Yt = list(zip(*Y))
    out = []
    for r in X:
        nz = [(j, x) for j, x in enumerate(r) if x]
        out.append([sum(x * c[j] for j, x in nz) for c in Yt])
    return out


def mat_pow(A, k):
    N = len(A)
    R = [[int(i == j) for j in range(N)] for i in range(N)]
    mul = mat_mul
    while k:
        if k & 1:
            R = mul(R, A)
        k >>= 1
        if k:
            A = mul(A, A)
    return R


def aff_eval(aff, mins, xs, k):
    """k cycles of an affine rule from the values xs (ints, or Polys for a symbolic proof): returns (new values,
    total steps).  The caller has checked that xs satisfies the minimums and that k does not exceed the counters."""
    rows, b, V, idx, A, D, counters, growth = aff[:8]
    Ak = mat_pow(A, k)
    sym = any(isinstance(x, Poly) for x in xs)
    z0 = []
    for m in idx:
        if sym:
            t = Poly({(): Fraction(1)})
            for v in m:
                t = t * Poly.of(xs[v])
        else:
            t = 1
            for v in m:
                t *= xs[v]
        z0.append(t)
    z0.append(0)

    def dot(row):
        out = Poly() if sym else 0
        for a, z in zip(row, z0):
            if a:
                out = out + a * z
        return out
    new = list(xs)
    for v in range(len(xs)):
        if (v,) in idx:
            new[v] = dot(Ak[idx[(v,)]])
        else:                      # x_v + b_v each cycle
            new[v] = xs[v] + k * b[v]
    S = dot(Ak[-1])
    if sym:
        S = S * Poly.of(Fraction(1, D))
    else:
        assert S % D == 0, (S, D)
        S //= D
    return new, S


# ---- drain jumps: many cycles of a one-cycle order rule at once (`drainjump=True`, setting option `j`) ----
#
# An order rule (option g) maps its lengths, in the coordinates w_u = (x_u - r_u) / md_u of its residue classes, by
# w -> G w + g (integers) and holds while finitely many linear conditions a.w + c >= 0 hold (the order conditions,
# the minimums, every new length >= 1).  When the homogeneous matrix Gt = [[G, g], [0, 1]] satisfies
# (Gt - I)^2 (Gt - 2I) = 0 (checked exactly), every linear function of w_j is A*2^j + B*j + C: an additive cycle
# (A = 0 throughout) or a geometric drain (x -> x - y - c while y -> 2y + d).  Such a function is linear, convex or
# concave in j, so the first cycle at which a condition fails is found exactly by bisection, and the step count
# sum_{j<k} P(x_j) is a sum of terms q^j j^e with a closed form.  The residue classes are kept by every cycle (checked
# on the rule: each new constant is r_v and each coefficient a multiple of md_v mod md_v), so k cycles are k valid
# applications of the rule.


def _first_neg(A, B, C, cap):
    """smallest integer j in [0, cap) with f(j) = A*2^j + B*j + C < 0, or cap if there is none"""
    def f(j):
        return (A << j) + B * j + C
    if cap <= 0:
        return cap
    if f(0) < 0:
        return 0
    if A == 0:
        if B >= 0:
            return cap
        return min(cap, C // (-B) + 1)
    if A < 0:
        # differences A*2^j + B decrease: f rises then falls, so with f(0) >= 0 the j with f(j) >= 0 are a prefix
        lo, hi = 0, 1
        while hi < cap and f(hi) >= 0:
            lo, hi = hi, min(2 * hi, cap)
        if hi >= cap:
            if f(cap - 1) >= 0:
                return cap
            hi = cap - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if f(mid) >= 0:
                lo = mid
            else:
                hi = mid
        return hi
    # A > 0: f falls while A*2^j + B < 0, then rises; its least value is at js, the first j with A*2^j + B >= 0
    js = 0
    if B < 0:
        js = max(0, (-B).bit_length() - A.bit_length() - 1)
        while (A << js) + B < 0:
            js += 1
    js = min(js, cap - 1)
    if f(js) >= 0:
        return cap
    lo, hi = 0, js
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if f(mid) >= 0:
            lo = mid
        else:
            hi = mid
    return hi


def _geo_sum(q, e, k):
    """sum_{j=0}^{k-1} q^j j^e (q a positive integer), exactly"""
    if q == 1:
        return sum(a * k ** i for i, a in enumerate(faulhaber(e)))
    from math import comb
    # R of degree e with q R(j+1) - R(j) = j^e; then the sum is q^k R(k) - R(0)
    rho = [Fraction(0)] * (e + 1)
    for t in range(e, -1, -1):
        s = Fraction(int(t == e)) - q * sum(rho[i] * comb(i, t) for i in range(t + 1, e + 1))
        rho[t] = s / (q - 1)
    return q ** k * sum(c * k ** i for i, c in enumerate(rho)) - rho[0]


def drain_plan(rule):
    """(G, g, conds, Pw-free data) for an order rule whose k cycles have the closed form above, or None"""
    cond, crow, P, mins = rule[7], rule[9], rule[4], rule[2]
    oc = rule[10] if len(rule) > 10 else None
    n = len(cond)
    for v, (md, r) in enumerate(cond):
        cc, ca = crow[v]
        if (cc - r) % md or any(a % md for a in ca.values()):
            return None
    G = [[crow[v][1].get(u, 0) // cond[v][0] for u in range(n)] for v in range(n)]
    g = [(crow[v][0] - cond[v][1]) // cond[v][0] for v in range(n)]
    Gt = [G[v] + [g[v]] for v in range(n)] + [[0] * n + [1]]
    I1 = [[Gt[i][j] - (i == j) for j in range(n + 1)] for i in range(n + 1)]
    I2 = [[Gt[i][j] - 2 * (i == j) for j in range(n + 1)] for i in range(n + 1)]
    if any(any(row) for row in mat_mul(mat_mul(I1, I1), I2)):
        return None
    conds = []      # (coefficients on w, constant): a.w + c >= 0 before each cycle
    for v, (md, r) in enumerate(cond):
        conds.append(({v: md}, r - mins[v]))
    for cc, ca in (oc or ()):
        conds.append((dict(ca), cc))
    for cc, ca in crow:
        conds.append((dict(ca), cc - 1))
    return (G, g, conds, P.deg())


class RecSim(Sim):
    """Sim with recursive rules (see the module docstring).  A rule is
    (spec, consts, mins, deltas, steps_poly, home, level, cond, aff): cond is None or one (mod, r) per variable (a
    residue condition), aff is None for an additive rule (each counted length changes by deltas[v] per cycle) and
    make_aff(...) for an affine one."""

    fold_tapes = None   # optional hook fold_tapes(L, R), run after each macro step in proofs (rleaccel_motif.py)

    def __init__(self, m, k=1, max_level=3, record=False, bitcap=1 << 20, affine="exp", collatz=True,
                 ordsplit=False, drainjump=False, **kw):
        super().__init__(m, k, **kw)
        # which affine rules to prove: "all", "exp" (only those with exponential growth), "off".  rleaccel_lean writes
        # an affine rule's cycle and its k cycles, but not its use inside a later rule's proof.
        self.affine = affine
        self.bitcap = bitcap    # an affine jump is cut short so that no length passes this many bits
        self.overflow = None
        self.naff = 0           # affine rules proved
        self.affjumps = 0
        self.max_level = max_level
        self.maxmod = MAXMOD    # largest modulus of a residue split (1: no splits)
        # record=True keeps the replay of every proved rule, in the order proved, for `rleaccel_lean` (Lean proofs):
        # (rule, start, events, end); start/end are (q, d, L, R) windows, events are
        # ('basic', before, ns, nq, nd, st) | ('chain', before, ns, st) | ('rule', before, rule, xs, k)
        self.record = record
        self.proofs = []
        self.nrec = 0           # rules whose proof used another rule
        self.collatz = collatz and not record   # one-cycle Collatz rules (rleaccel_lean does not write them)
        self.ncoll = 0          # Collatz rules proved
        # order splits: when a proof fails, it is redone with every undecided comparison of symbolic lengths (which
        # of two runs drains first, whether a length with a negative coefficient stays positive, whether an inner
        # rule applies) decided by the current concrete lengths and kept as a linear condition of the rule.  Such a
        # rule is taken one cycle at a time, like a Collatz rule (`ordsplit=False` turns them off)
        self.ordsplit = ordsplit and not record
        self.nord = 0           # rules with order conditions proved
        self.ordjumps = 0       # and applied
        # drain jumps (`drainjump=True`, option j, only with order splits): k cycles of an order rule at once when
        # its cycle is additive or a geometric drain (see drain_plan)
        self.drainjump = drainjump and self.ordsplit
        self.ndrain = 0         # drain jumps of 2 or more cycles
        self.draincycles = 0    # cycles they took
        self.drain_check = False    # True: redo every drain jump one cycle at a time and compare (tests)
        self._dplans = {}
        self.colljumps = 0      # and applied
        self.nsplits = 0        # proofs redone with a residue split
        self.ncondjumps = 0     # applications of rules with a residue condition
        self.levels = {}

    def apply_aff(self, rule, xs):
        mins, home, aff = rule[2], rule[5], rule[8]
        b, counters, growth = aff[1], aff[6], aff[7]
        if not counters:
            self.nonhalt = "affine cycle rule repeats forever"
            return True
        k = min((xs[v] - mins[v]) // (-b[v]) + 1 for v in counters)
        if growth:
            cur = max(x.bit_length() for x in xs)
            kmax = (self.bitcap - cur) // growth
            if kmax < 1:
                self.overflow = "length over %d bits" % self.bitcap
                return False
            k = min(k, kmax)
        new, st = aff_eval(aff, mins, xs, k)
        L, R = self.L[-self.W:], self.R[-self.W:]
        for v, x in enumerate(new):
            side, i = home[v]
            (L if side == 0 else R)[i][1] = x
        self.steps += st
        self.njumps += 1
        self.affjumps += 1
        return True

    def apply_drain(self, rule, xs):
        """k >= 2 cycles of an order rule at once (drain_plan); None when the rule or the lengths do not allow it"""
        key = id(rule)
        if key not in self._dplans:
            self._dplans[key] = (rule, drain_plan(rule))
        plan = self._dplans[key][1]
        if plan is None:
            return None
        G, g, conds, _ = plan
        cond, P, home = rule[7], rule[4], rule[5]
        n = len(xs)
        w0 = [(x - r) // md for x, (md, r) in zip(xs, cond)]
        w1 = [sum(G[v][u] * w0[u] for u in range(n) if G[v][u]) + g[v] for v in range(n)]
        w2 = [sum(G[v][u] * w1[u] for u in range(n) if G[v][u]) + g[v] for v in range(n)]

        def abc(f0, f1, f2):
            A = f2 - 2 * f1 + f0
            return A, f1 - f0 - A, f0 - A
        comp = [abc(w0[v], w1[v], w2[v]) for v in range(n)]
        cap = 10 ** 18
        if any(A for A, _, _ in comp):
            cap = min(cap, self.bitcap - max(x.bit_length() for x in xs) - 2)
        if cap < 2:
            return None
        k = cap
        for a, c in conds:
            A = sum(av * comp[u][0] for u, av in a.items())
            B = sum(av * comp[u][1] for u, av in a.items())
            C = sum(av * comp[u][2] for u, av in a.items()) + c
            k = min(k, _first_neg(A, B, C, k))
            if k < 2:
                return None
        # x_v(j) = md_v (A_v 2^j + B_v j + C_v) + r_v as polynomials in (E = 2^j, j): {(a, e): coefficient}
        xpol = []
        for v, (md, r) in enumerate(cond):
            A, B, C = comp[v]
            t = {}
            for key2, c in (((1, 0), md * A), ((0, 1), md * B), ((0, 0), md * C + r)):
                if c:
                    t[key2] = c
            xpol.append(t)
        st = Fraction(0)
        for mono, c in P.t.items():
            term = {(0, 0): Fraction(c)}
            for v in mono:
                nt = {}
                for (a1, e1), c1 in term.items():
                    for (a2, e2), c2 in xpol[v].items():
                        kk = (a1 + a2, e1 + e2)
                        nt[kk] = nt.get(kk, 0) + c1 * c2
                term = nt
            for (a, e), c1 in term.items():
                if c1:
                    st += c1 * _geo_sum(1 << a, e, k)
        assert st.denominator == 1, st
        st = st.numerator
        new = [md * ((A << k) + B * k + C) + r for (A, B, C), (md, r) in zip(comp, cond)]
        if self.drain_check:
            ys, tot = list(xs), 0
            crow, oc = rule[9], rule[10]
            for _ in range(k):
                assert cond_ok(cond, ys) and all(y >= mn for y, mn in zip(ys, rule[2])), (ys, rule)
                ws = [(y - r) // md for y, (md, r) in zip(ys, cond)]
                assert all(cc + sum(a * ws[u] for u, a in ca.items()) >= 0 for cc, ca in oc), (ys, rule)
                tot += poly_at(P, ys)
                ys = [cc + sum(a * ws[u] for u, a in ca.items()) for cc, ca in crow]
                assert all(y >= 1 for y in ys), (ys, rule)
            assert ys == new and tot == st, (k, ys, new, tot, st)
        L, R = self.L[-self.W:], self.R[-self.W:]
        for v, x in enumerate(new):
            side, i = home[v]
            (L if side == 0 else R)[i][1] = x
        self.steps += st
        self.njumps += 1
        self.ordjumps += 1
        self.ndrain += 1
        self.draincycles += k
        return True

    def apply_coll(self, rule, xs):
        """one cycle of a Collatz rule: lengths x_u = md_u * w_u + r_u, each length ends as c + sum_u a_u w_u"""
        cond, crow, P, home = rule[7], rule[9], rule[4], rule[5]
        if not cond_ok(cond, xs):
            return False
        if self.drainjump and len(rule) > 10 and rule[10]:
            done = self.apply_drain(rule, xs)
            if done is not None:
                return done
        ws = [(x - r) // md for x, (md, r) in zip(xs, cond)]
        oc = rule[10] if len(rule) > 10 else None
        if oc and any(cc + sum(a * ws[u] for u, a in ca.items()) < 0 for cc, ca in oc):
            return False
        new = [cc + sum(a * ws[u] for u, a in ca.items()) for cc, ca in crow]
        if any(x < 1 for x in new):
            return False
        st = poly_at(P, xs)
        if isinstance(st, Fraction):
            assert st.denominator == 1, st
            st = st.numerator
        L, R = self.L[-self.W:], self.R[-self.W:]
        for v, x in enumerate(new):
            side, i = home[v]
            (L if side == 0 else R)[i][1] = x
        self.steps += int(st)
        self.njumps += 1
        if oc:
            self.ordjumps += 1
        else:
            self.colljumps += 1
        return True

    # ---- concrete application ----
    def apply_rule(self, rule):
        spec, consts, mins, deltas, P, home, level = rule[:7]
        cond = rule[7] if len(rule) > 7 else None
        L, R = self.L[-self.W:], self.R[-self.W:]
        xs = []
        for side, cur in ((0, L), (1, R)):
            sp = spec[side]
            cs = consts[side]
            if len(cur) != len(sp):
                return False
            for i in range(len(cur)):
                c = cur[i][1]
                v = sp[i]
                if v is None:
                    if c != cs[i]:
                        return False
                else:
                    if c == INF or c < mins[v]:
                        return False
                    xs.append(c)
        if len(rule) > 9 and rule[9] is not None:
            return self.apply_coll(rule, xs)
        if len(rule) > 8 and rule[8] is not None:
            return self.apply_aff(rule, xs)
        if not cond_ok(cond, xs):
            return False
        k = None
        for v, dl in enumerate(deltas):
            if dl < 0:
                kk = (xs[v] - mins[v]) // (-dl) + 1
                if k is None or kk < k:
                    k = kk
        if once_only(cond, deltas):
            k = 1
        if k is None:
            self.nonhalt = "cycle rule repeats forever"
            return True
        if P.deg() <= 1:
            st = P.t.get((), 0) * k
            for v, dl in enumerate(deltas):
                a = P.t.get((v,), 0)
                if a:
                    st += a * (k * xs[v] + dl * (k * (k - 1) // 2))
        else:
            st = sum_over_cycles(P, {v: xs[v] for v in range(len(xs))}, deltas, k).const()
        if isinstance(st, Fraction):
            assert st.denominator == 1, st
            st = st.numerator
        for v, dl in enumerate(deltas):
            side, i = home[v]
            (L if side == 0 else R)[i][1] = xs[v] + k * dl
        self.steps += int(st)
        self.njumps += 1
        if cond:
            self.ncondjumps += 1
        return True

    def run(self, max_macro, stop=None):
        past = self.past
        rules = self.rules
        fails = self.fails
        while self.nmacro < max_macro and self.halted is None and self.nonhalt is None and self.overflow is None:
            self.nmacro += 1
            if self.prove:
                sig = self.sig()
                rl = rules.get(sig)
                done = False
                if rl:
                    for r in rl:
                        if self.apply_rule(r):
                            done = True
                            break
                if done:
                    continue          # past shapes are kept: an outer cycle may contain this jump
                old = past.get(sig)
                if old is not None:
                    nl = self.nmacro - old[4]
                    if (nl == old[6] and nl <= self.maxloop and fails.get(sig, 0) < 3
                            and self.proofcost <= 2 * self.nmacro + 100000):
                        self.proofcost += nl
                        try:
                            r = self.prove_split(sig, old, nl)
                            if self.ordsplit and any(same_rule(x, r) for x in rules.get(sig, ())):
                                raise ProofFail("proved again")     # it did not apply here: count a failure
                            rules.setdefault(sig, []).append(r)
                            self.nrules += 1
                            if self.apply_rule(r):
                                past.clear()
                                continue
                        except ProofFail:
                            fails[sig] = fails.get(sig, 0) + 1
                past[sig] = (self.q, self.d, [r[:] for r in self.L[-self.W:]], [r[:] for r in self.R[-self.W:]],
                             self.nmacro, self.steps, self.nmacro - old[4] if old is not None else 0)
                if len(past) > 20000:
                    past.clear()
                if len(rules) > 200000:
                    rules.clear()
                    fails.clear()
            self.basic()
            if stop is not None and self.steps >= stop:
                break

    def prove_split(self, sig, old, nloops):
        """try_prove, redone with a residue split each time the proof asks for one; the residue is that of the
        current concrete length, so the rule fits the run where it was found"""
        split = {}
        order = False
        while True:
            try:
                return self.try_prove(sig, old, nloops, split, order)
            except ProofFail:
                if order or not self.ordsplit:
                    raise
                order = True
                split = {}
                self.proofcost += nloops
            except NeedSplit as e:
                # rleaccel_lean has no residue conditions yet: a recorded run proves only unsplit rules
                if self.record or e.mod > self.maxmod or len(split) >= 3 or split.get(e.v, (1, 0))[0] >= e.mod:
                    raise ProofFail("split")
                side, i = self._home_of(old, e.v)
                cur = (self.L if side == 0 else self.R)[-self.W:][i][1]
                split[e.v] = (e.mod, cur % e.mod)
                self.nsplits += 1
                self.proofcost += nloops

    def _home_of(self, old, v):
        oL, oR = old[2], old[3]
        curL, curR = self.L[-self.W:], self.R[-self.W:]
        n = 0
        for side, src, cur in ((0, oL, curL), (1, oR, curR)):
            for i, (s, c) in enumerate(src):
                if c != INF and (c != cur[i][1] or c >= self.gen_thresh):
                    if n == v:
                        return side, i
                    n += 1
        raise ProofFail("no such variable")

    # ---- symbolic proof of one cycle (macro steps and earlier rules) ----
    def try_prove(self, sig, old, nloops, split=None, order=False):
        """split: var -> (mod, r): that length is mod * w + r, and the proof variable stands for w"""
        oq, od, oL, oR = old[:4]
        split = split or {}
        self.nproofs += 1
        nv = 0
        mins = []
        home = []
        L = []
        R = []
        curL, curR = self.L[-self.W:], self.R[-self.W:]
        for side, src, cur, dst in ((0, oL, curL, L), (1, oR, curR, R)):
            if len(src) != len(cur):
                raise ProofFail("window size")
            for i, (s, c) in enumerate(src):
                if c != INF and (c != cur[i][1] or c >= self.gen_thresh):
                    md, r = split.get(nv, (1, 0))
                    dst.append([s, Lin(r, {nv: md})])
                    mins.append(0 if r >= 1 else 1)        # the length is at least 1
                    home.append((side, i))
                    nv += 1
                else:
                    dst.append([s, c])
        q, d = oq, od
        rec = [] if self.record else None
        # concrete values of the proof variables (w for a split length), for order splits
        conc = {}
        for v, (side, i) in enumerate(home):
            md, r = split.get(v, (1, 0))
            conc[v] = ((curL, curR)[side][i][1] - r) // md
        conds = []      # order conditions: Lin e with e >= 0

        def snap():
            return (q, d, [p[:] for p in L], [p[:] for p in R])
        start = snap() if rec is not None else None
        steps = Poly()
        mm = self.mm
        W = self.W
        level = 1
        fold = self.fold_tapes

        def decide_ge(e, t):
            """e >= t for e int or Lin: by the minimums when they settle it, else (order splits) by the concrete
            lengths, kept as a condition of the rule"""
            if isinstance(e, int):
                return e >= t
            if all(a >= 0 for a in e.a.values()) and lower(e) >= t:
                return True
            if not order:
                raise ProofFail("order")
            if len(conds) >= 8:
                raise ProofFail("too many order conditions")
            val = e.c + sum(a * conc[v] for v, a in e.a.items())
            if val >= t:
                conds.append(e.add(-t))
                return True
            conds.append(Lin(t - 1 - e.c, {v: -a for v, a in e.a.items()}))
            return False

        def lower(e):
            """the least value of e under the current minimums (e int or Lin with nonnegative coefficients)"""
            if isinstance(e, int):
                return e
            lo = e.c
            for v, a in e.a.items():
                if a < 0:
                    raise ProofFail("neg coef")
                lo += a * mins[v]
            return lo

        def need_pos(e, extra):
            if isinstance(e, int):
                return e >= 1 + extra
            if any(a < 0 for a in e.a.values()):
                if order and decide_ge(e, 1 + extra):
                    return True
                raise ProofFail("cannot bound")
            if lower(e) >= 1 + extra:
                return True
            if len(e.a) == 1:
                (v, a), = e.a.items()
                if a >= 1:
                    mins[v] = -((e.c - 1 - extra) // a)      # least w with a*w + c >= 1 + extra
                    return True
            if order and decide_ge(e, 1 + extra):
                return True
            raise ProofFail("cannot bound")

        def residue(e, md):
            """e mod md if it does not depend on the variables, else NeedSplit on a variable that decides it"""
            if isinstance(e, int):
                return e % md
            for v, a in sorted(e.a.items()):
                if a % md:
                    return NeedSplit(v, split.get(v, (1, 0))[0] * (md // gcd(a, md)))
            return e.c % md

        def addc(a, b):
            if isinstance(a, int) and isinstance(b, int):
                return a + b
            if isinstance(a, int):
                return b.add(a)
            return a.add(b)

        def push(stack, ns, cnt):
            o = stack[-1] if stack else (None, None)
            if o[0] == ns:
                if o[1] != INF:
                    o[1] = addc(o[1], cnt)
            else:
                stack.append([ns, cnt])
            if fold is not None:
                fold(L, R)

        def try_aff(r, xs, wL, wR):
            """an affine rule inside a proof: only with concrete counters (so k is a number); the other lengths may be
            symbolic, and come out as linear expressions with coefficients a^k"""
            rmins, rhome, rlevel, aff = r[2], r[5], r[6], r[8]
            b, counters, growth = aff[1], aff[6], aff[7]
            if not counters or any(not isinstance(xs[v], int) for v in counters):
                return None
            k = min((xs[v] - rmins[v]) // (-b[v]) + 1 for v in counters)
            if k * max(growth, 1) > 4096:
                return None
            new, stp = aff_eval(aff, rmins, [Poly.of(x) for x in xs], k)
            for v, e in enumerate(new):
                if e.deg() > 1:
                    raise ProofFail("affine value not linear")
                c0 = e.t.get((), Fraction(0))
                a = {}
                for key, c in e.t.items():
                    if key:
                        a[key[0]] = c
                if any(Fraction(c).denominator != 1 for c in list(a.values()) + [c0]):
                    raise ProofFail("affine value not integral")
                val = Lin(int(c0), {u: int(c) for u, c in a.items()}) if a else int(c0)
                side, i = rhome[v]
                (wL if side == 0 else wR)[i][1] = val
            return stp, rlevel, xs, k

        def try_rule(r):
            """apply rule r to the symbolic window if it surely applies; None if it surely does not; ProofFail if
            undecided"""
            spec, consts, rmins, rdeltas, P, rhome, rlevel = r[:7]
            rcond = r[7] if len(r) > 7 else None
            if rlevel >= self.max_level:
                return None
            wL, wR = L[-W:], R[-W:]
            xs = []
            for side, cur in ((0, wL), (1, wR)):
                sp = spec[side]
                cs = consts[side]
                if len(cur) != len(sp):
                    return None
                for i in range(len(cur)):
                    c = cur[i][1]
                    v = sp[i]
                    if v is None:
                        if isinstance(c, Lin):
                            if not c.a and c.c == cs[i]:
                                continue
                            return None
                        if c != cs[i]:
                            return None
                    else:
                        if c == INF:
                            return None
                        if isinstance(c, int):
                            if c < rmins[v]:
                                return None
                        elif order and (any(a < 0 for a in c.a.values()) or lower(c) < rmins[v]):
                            if not decide_ge(c, rmins[v]):
                                return None
                        elif lower(c) < rmins[v]:
                            return None     # not sure it applies: take plain macro steps instead
                        xs.append(c)
            if len(r) > 9 and r[9] is not None:
                return None             # a Collatz rule is not used inside proofs: plain macro steps instead
            if len(r) > 8 and r[8] is not None:
                return try_aff(r, xs, wL, wR)
            if rcond:
                for v, (md, rr) in enumerate(rcond):
                    if md > 1:
                        res = residue(xs[v], md)
                        if isinstance(res, NeedSplit):
                            raise res
                        if res != rr:
                            return None
            dec = [v for v, dl in enumerate(rdeltas) if dl < 0]
            if once_only(rcond, rdeltas):
                k = 1
            elif not dec:
                return None
            elif all(isinstance(x, int) for x in xs):
                k = min((xs[v] - rmins[v]) // (-rdeltas[v]) + 1 for v in dec)
            else:
                if len(dec) != 1:
                    if not order or any(rdeltas[v] != -1 for v in dec):
                        return None
                    # which run drains first: decided by the concrete lengths, kept as order conditions
                    ks = [(Lin(xs[v]) if isinstance(xs[v], int) else xs[v]).add(1 - rmins[v]) for v in dec]
                    vals = [e.c + sum(a * conc[u] for u, a in e.a.items()) for e in ks]
                    j = vals.index(min(vals))
                    for i2, e in enumerate(ks):
                        if i2 != j:
                            decide_ge(e.add(ks[j], -1), 0)
                    dec = [dec[j]]
                md = -rdeltas[dec[0]]
                xb = xs[dec[0]]
                if md > 1 and self.record:
                    return None         # rleaccel_lean takes symbolic jumps of one cell per cycle only
                if md > 1:
                    # k = (xb - min) // md + 1 is linear only when the variables of xb have coefficients divisible
                    # by md; otherwise split a variable by its residue and redo the proof
                    res = residue(xb, md)
                    if isinstance(res, NeedSplit):
                        raise res
                    if isinstance(xb, int):
                        k = (xb - rmins[dec[0]]) // md + 1
                    else:
                        k = Lin((xb.c - rmins[dec[0]]) // md + 1, {v: a // md for v, a in xb.a.items()})
                else:
                    k = (xb.add(1 - rmins[dec[0]]) if isinstance(xb, Lin) else xb - rmins[dec[0]] + 1)
            # new lengths
            for v, dl in enumerate(rdeltas):
                side, i = rhome[v]
                tgt = (wL if side == 0 else wR)[i]
                if dl:
                    if isinstance(k, int):
                        tgt[1] = addc(xs[v], k * dl)
                    else:
                        base = xs[v] if isinstance(xs[v], Lin) else Lin(xs[v])
                        tgt[1] = base.add(k, dl)
                    if isinstance(tgt[1], Lin) and not tgt[1].a:
                        tgt[1] = tgt[1].c
            stp = sum_over_cycles(P, {v: Poly.of(xs[v]) for v in range(len(xs))}, rdeltas, k)
            return stp, rlevel, xs, k

        n = 0
        while True:
            if n > 0 and q == oq and d == od and len(L) == len(oL) and len(R) == len(oR) and \
                    all(a[0] == b[0] for a, b in zip(L, oL)) and all(a[0] == b[0] for a, b in zip(R, oR)):
                break
            if n >= max(nloops, 1) * 4 + 50 or n > self.maxloop:
                raise ProofFail("too long")
            n += 1
            # an earlier rule, as the concrete run would try it
            sg = (q, d, tuple(r[0] for r in L[-W:]), tuple(r[0] for r in R[-W:]))
            applied = False
            for r in self.rules.get(sg, ()):
                before = snap() if rec is not None else None
                res = try_rule(r)
                if res is not None:
                    stp, rl, rxs, rk = res
                    if rec is not None:
                        rec.append(("rule", before, r, rxs, rk))
                    steps = steps + stp
                    level = max(level, rl + 1)
                    applied = True
                    break
            if applied:
                continue
            stack, other = (R, L) if d == 1 else (L, R)
            if not stack:
                raise ProofFail("left the window")
            top = stack[-1]
            sym, cnt = top
            tr = mm.trans(q, sym, d)
            if tr[0] != "ok":
                raise ProofFail("halt in proof")
            _, ns, nq, nd, st = tr
            if rec is not None:
                rec.append(("chain", snap(), ns, st) if nq == q and nd == d else ("basic", snap(), ns, nq, nd, st))
            if nq == q and nd == d:
                if cnt == INF:
                    raise ProofFail("inf")
                stack.pop()
                steps = steps + Poly.of(cnt) * st
                push(other, ns, cnt)
                continue
            if cnt != INF:
                if isinstance(cnt, int):
                    if cnt == 1:
                        stack.pop()
                    else:
                        top[1] = cnt - 1
                else:
                    need_pos(cnt, 1)
                    top[1] = cnt.add(-1)
            push(other if nd == d else stack, ns, 1)
            q, d = nq, nd
            steps = steps + st
        deltas = [None] * nv
        rows = []
        crow = []
        coll = False
        spec = ([], [])
        vi = 0
        for side, fin, src in ((0, L, oL), (1, R, oR)):
            for i, (s, c) in enumerate(fin):
                if s != src[i][0]:
                    raise ProofFail("sym")
                if vi < nv and home[vi] == (side, i):
                    md, r = split.get(vi, (1, 0))
                    if split:
                        # in w-space: the length ends as c.c + sum_u a_u w_u (w_u the split variables, or the
                        # length itself when not split).  Its own variable times md is an additive row; anything
                        # else (x = 2w + 1 -> 3w + 4) makes a one-cycle Collatz rule.
                        if c == INF:
                            raise ProofFail("inf")
                        cc, ca = (c, {}) if isinstance(c, int) else (c.c, dict(c.a))
                        if any(a < 0 for a in ca.values()) and not conds:
                            raise ProofFail("negative coefficient")
                        crow.append((cc, ca))
                        if ca != {vi: md} and not conds:
                            if not self.collatz:
                                raise ProofFail("not own var")
                            coll = True
                        deltas[vi] = cc - r
                        rows.append({vi: 1})
                    elif c == INF:
                        raise ProofFail("inf")
                    elif isinstance(c, int):
                        rows.append({})
                        deltas[vi] = c
                        crow.append((c, {}))
                    else:
                        if any(a < 0 for a in c.a.values()) and not conds:
                            raise ProofFail("negative coefficient")
                        rows.append(dict(c.a))
                        deltas[vi] = c.c
                        crow.append((c.c, dict(c.a)))
                    spec[side].append(vi)
                    vi += 1
                else:
                    if (c.c if isinstance(c, Lin) and not c.a else c) != src[i][1]:
                        raise ProofFail("const changed")
                    spec[side].append(None)
        consts = ([c for _, c in oL], [c for _, c in oR])
        if conds:
            # an order-split rule: one cycle at a time, on lengths in its residue classes that meet its conditions
            # (rule[10]: each a constant and coefficients of the w's, >= 0); each length ends as c + sum a_u w_u
            # (any signs, rule[9]).  Minimums and steps are stated in x, as for split rules below.
            cond = []
            sub = {}
            for v in range(nv):
                md, r = split.get(v, (1, 0))
                cond.append((md, r))
                if md > 1:
                    mins[v] = md * mins[v] + r
                    sub[v] = Poly({(v,): Fraction(1, md), (): Fraction(-r, md)})
            self.nord += 1
            self.levels[level] = self.levels.get(level, 0) + 1
            oc = tuple((e.c, dict(e.a)) for e in conds)
            return (spec, consts, mins, deltas, steps.subst(sub) if sub else steps, home, level, tuple(cond), None,
                    tuple(crow), oc)
        aff = None
        if any(rows[v] != {v: 1} for v in range(nv)):
            # an affine (multiplying) rule: every length must stay at or above its minimum in every cycle.  A counter
            # (x -> x - c) fixes the number of cycles; any other row has nonnegative coefficients, so it is least at
            # the minimums, and that least value must be at least the minimum.
            for v in range(nv):
                if rows[v] == {v: 1} and deltas[v] < 0:
                    continue
                if sum(a * mins[u] for u, a in rows[v].items()) + deltas[v] < mins[v]:
                    raise ProofFail("affine row may fall below its minimum")
            if self.affine == "off":
                raise ProofFail("affine rules off")
            aff = make_aff(rows, deltas, mins, steps)
            if self.affine == "exp" and not aff[8]:
                raise ProofFail("affine rule without exponential growth")
            self.naff += 1
        if level > 1:
            self.nrec += 1
        self.levels[level] = self.levels.get(level, 0) + 1
        if not split:
            rule = (spec, consts, mins, deltas, steps, home, level, None, aff)
            if rec is not None:
                self.proofs.append((rule, start, rec, snap()))
            return rule
        # back from w to the length x = mod * w + r: minimums, and the step polynomial in x
        cond = []
        sub = {}
        for v in range(nv):
            md, r = split.get(v, (1, 0))
            cond.append((md, r))
            if md > 1:
                mins[v] = md * mins[v] + r
                sub[v] = Poly({(v,): Fraction(1, md), (): Fraction(-r, md)})
        if coll:
            self.ncoll += 1
            return (spec, consts, mins, deltas, steps.subst(sub), home, level, tuple(cond), None, tuple(crow))
        return (spec, consts, mins, deltas, steps.subst(sub), home, level, tuple(cond))



def probe(m, budget, ks=(1, 2, 3, 4, 5, 6), chunk=5000, affine="exp", backs=(0, 1), collatz=True):
    """Choose the block size and back-window setting (0 = none, w = w blocks behind) by running every combination
    for `budget` seconds in all (round robin, equal time each).  Returns the simulators, furthest first; a run that
    ended (halt or a non-halt verdict) comes first."""
    import time
    sims = [RecSim(m, k, back=b, affine=affine, collatz=collatz) for k in ks for b in backs]
    used = [0.0] * len(sims)
    each = budget / len(sims)
    while True:
        live = [i for i, s in enumerate(sims) if used[i] < each and s.halted is None and s.nonhalt is None
                and s.overflow is None]
        if not live or len(live) < len(sims) and any(sims[i].halted or sims[i].nonhalt for i in range(len(sims))):
            break
        for i in live:
            t = time.time()
            sims[i].run(sims[i].nmacro + chunk)
            used[i] += time.time() - t
    return sorted(sims, key=lambda s: (s.halted is None and s.nonhalt is None, -s.steps))


def label(s):
    """'2', '2b', '2b3' (block size, back width); a motif tape adds 'm' (or 'mW' for words up to W cells other than 12),
    and options other than the default add ':' and letters: a = affine 'all', o = affine 'off', s = no residue splits,
    c = no Collatz rules, g = order splits (geometric drains), j = order splits with drain jumps (implies g)"""
    t = "%d%s" % (s.k, "" if not s.back else "b" if s.back == 1 else "b%d" % s.back)
    mw = getattr(s, "maxw", None)
    if mw:
        t += "m" if mw == 12 else "m%d" % mw
    o = {"all": "a", "off": "o"}.get(getattr(s, "affine", "exp"), "") + ("s" if getattr(s, "maxmod", MAXMOD) == 1 else "") \
        + ("c" if not getattr(s, "collatz", True) else "") + ("j" if getattr(s, "drainjump", False) else "g" if getattr(s, "ordsplit", False) else "")
    o = "".join(sorted(o))
    return t + (":" + o if o else "")


def parse_k(ka):
    """'2' -> (2, 0), '2b' -> (2, 1), '2b2' -> (2, 2)"""
    k, b, w = ka.partition("b")
    return int(k), (int(w) if w else 1) if b else 0


if __name__ == "__main__":
    import time
    import math
    sys.set_int_max_str_digits(0)
    aff_mode = "exp"
    for a in list(sys.argv):
        if a.startswith("--affine="):
            aff_mode = a.split("=", 1)[1]
            sys.argv.remove(a)
    coll = "--no-collatz" not in sys.argv
    if not coll:
        sys.argv.remove("--no-collatz")
    order = "--order" in sys.argv
    if order:
        sys.argv.remove("--order")
    djump = "--drain" in sys.argv
    if djump:
        sys.argv.remove("--drain")
    m = sys.argv[1]
    ka = sys.argv[2] if len(sys.argv) > 2 else "2"
    t0 = time.time()
    if ka == "auto":
        try:
            from .rleaccel_auto import main as auto_main
        except ImportError:
            from rleaccel_auto import main as auto_main
        auto_main([m] + sys.argv[3:])
        sys.exit(0)
    if ka in ("probe", "probe2"):
        budget = float(sys.argv[3]) if len(sys.argv) > 3 else 60
        ranked = probe(m, float(sys.argv[4]) if len(sys.argv) > 4 else budget / 4, affine=aff_mode,
                       backs=(0, 1, 2) if ka == "probe2" else (0, 1), collatz=coll)
        print("probe:", " ".join("%s:%.1f" % (label(r), math.log10(max(r.steps, 1))) for r in ranked), flush=True)
        s = ranked[0]
    else:
        k, w = parse_k(ka)
        s = RecSim(m, k, back=w, affine=aff_mode, collatz=coll, ordsplit=order or djump, drainjump=djump)
    if len(sys.argv) > 4 and sys.argv[3] == "--macro":
        s.run(int(float(sys.argv[4])))
    else:
        budget = float(sys.argv[3]) if len(sys.argv) > 3 else 60
        while s.halted is None and s.nonhalt is None and s.overflow is None and time.time() - t0 < budget:
            s.run(s.nmacro + 20000)
    print("K", label(s), "macro", s.nmacro, "log10steps %.2f" % math.log10(max(s.steps, 1)), "rules", s.nrules,
          "levels", s.levels, "jumps", s.njumps, "affine", "%d/%d" % (s.naff, s.affjumps), "collatz", "%d/%d" % (s.ncoll, s.colljumps),
          "order", "%d/%d" % (s.nord, s.ordjumps), "drain", "%d/%d" % (s.ndrain, s.draincycles), "%.0fs" % (time.time() - t0),
          "HALT" if s.halted else (s.nonhalt or s.overflow or "open"))
