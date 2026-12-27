"""Self test (about a minute): known theorems, and differential tests against brute force.
usage: python3 -m autoseq.selftest [seed]   (from tools/py)"""
import random
import sys
import time

from autoseq import AutSeq, Checker, DFA, max_run, factors, occurs, parse
from autoseq import dfa as D
from autoseq.formula import brute, free_vars
from autoseq.library import (thue_morse, period_doubling, rudin_shapiro, paperfolding, ruler, ruler_mod, pascal,
                             digit_sum_mod)

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261223
rng = random.Random(seed)
t0 = time.time()


def brute_run(w, good):
    best, bs, cur = 0, None, 0
    for i, x in enumerate(w):
        cur = cur + 1 if good(x) else 0
        if cur > best:
            best, bs = cur, i - cur + 1
    return best, bs


def rand_seq(k, n, vals, dim=1):
    """A random zero-invariant DFAO with n states."""
    nl = k ** dim
    delta = [[rng.randrange(n) for _ in range(nl)] for _ in range(n)]
    delta[0][0] = 0
    return AutSeq(k, delta, [rng.choice(vals) for _ in range(n)], 0, dim)


# ---- 1. definitions of the library sequences ------------------------------------------------------------------------
T, PD, RS, PF = thue_morse(), period_doubling(), rudin_shapiro(), paperfolding()
N = 2048
assert T.prefix(N) == [bin(n).count("1") % 2 for n in range(N)]
v2 = lambda n: (n & -n).bit_length() - 1
assert PD.prefix(N) == [v2(n + 1) % 2 for n in range(N)]
assert RS.prefix(N) == [bin(n & (n >> 1)).count("1") % 2 for n in range(N)]
pf = lambda m: 1 - ((m >> (v2(m) + 1)) & 1)        # m >= 1
assert PF.prefix(N) == [pf(n + 1) for n in range(N)]
assert ruler(4).prefix(N) == [min(4, v2(n + 1)) for n in range(N)]
assert ruler_mod(3).prefix(N) == [v2(n + 1) % 3 for n in range(N)]
v3 = lambda n: 0 if n % 3 else 1 + v3(n // 3)
assert ruler(2, 3).prefix(N) == [min(2, v3(n + 1)) for n in range(N)]
from math import comb
for p in (2, 3, 5):
    P = pascal(p)
    assert all(P[n, j] == comb(n, j) % p for n in range(40) for j in range(40))
assert AutSeq.periodic(2, [1, 0, 0], [5, 5]).prefix(50) == ([5, 5] + [1, 0, 0] * 16)
assert AutSeq.periodic(3, [0, 1, 2, 3, 4]).prefix(50) == [n % 5 for n in range(50)]
print("library sequences ok")

# ---- 2. known theorems --------------------------------------------------------------------------------------------
ck = Checker(2)
for name, s in (("T", T), ("PD", PD), ("RS", RS), ("PF", PF), ("P", pascal(2)), ("R", ruler(6))):
    ck.add_seq(name, s)
# Thue 1912: no overlaps in Thue-Morse; squares have order 2^a or 3*2^a
assert not ck.decide("E i, n. n >= 1 & A j <= n. T[i+j] = T[i+j+n]")
sq = ck.compile("n >= 1 & E i. A j < n. T[i+j] = T[i+j+n]")
assert sq.members(200) == sorted(x for x in range(1, 200) if any(x == m << a for m in (1, 3) for a in range(9)))
assert not sq.is_finite() and sq.max() == float("inf") and sq.min() == 1
# Thue-Morse is not eventually periodic, is uniformly recurrent, contains no cube
assert not ck.decide("E p, m. p >= 1 & A n. n >= m -> T[n] = T[n+p]")
assert ck.decide("A i, n. E c. A j. E l. l >= j & l < j + c & A u < n. T[i+u] = T[l+u]")
assert not ck.decide("E i, n. n >= 1 & A j < 2*n. T[i+j] = T[i+j+n]")
# period doubling: cubes exist, fourth powers do not; Rudin-Shapiro: longest run 4; paperfolding: squares of order 1, 3, 5
assert ck.decide("E i, n. n >= 1 & A j < 2*n. PD[i+j] = PD[i+j+n]")
assert not ck.decide("E i, n. n >= 1 & A j < 3*n. PD[i+j] = PD[i+j+n]")
assert ck.compile("n >= 1 & E i. A j < n. PF[i+j] = PF[i+j+n]").members(100) == [1, 3, 5]
assert ck.max("E n. A i < L. RS[n+i] = 0") == 4 and ck.max("E n. A i < L. T[n+i] = 1") == 2
# T[n+1] xor T[n] = 1 - PD[n], and so T is the prefix XOR of 1 - PD
assert ck.decide("A n. (T[n] = T[n+1]) <-> PD[n] = 1")
assert PD.map(lambda v: 1 - v).running_sum(2, inclusive=False).same_as(T)
assert digit_sum_mod(2).same_as(T)
# Pascal mod 2: Lucas, the edges, the addition rule, and rows 2^a - 1 are all ones
assert ck.decide("A n, j. j > n -> P[n, j] = 0")
assert ck.decide("A n. P[n, 0] = 1 & P[n, n] = 1")
assert ck.decide("A n, j. (P[n+1, j+1] = 1) <-> (P[n, j] != P[n, j+1])")
full = ck.compile("A j <= n. P[n, j] = 1")
assert full.members(70) == [0, 1, 3, 7, 15, 31, 63]
# a run of zeros in column j of Pascal mod 2, starting at row >= j, has length at most 2j
assert ck.decide("A j, n, L. (n >= j & A i < L. P[n+i, j] = 0) -> L <= 2*j")
# ruler: R[n] >= 3 exactly when 8 divides n+1; values 6 recur with bounded gaps but never twice in a row
assert ck.decide("A n. R[n] >= 3 <-> E m. n + 1 = 8*m")
assert ck.max("E n. A i < L. R[n+i] < 6") == 63 and ck.max("E n. A i < L. R[n+i] = 6") == 1
# predicates
ck.define("run", "A i < L. T[n+i] = 1", params=("n", "L"))
assert ck.decide("E n. $run(n, 2)") and not ck.decide("E n. $run(n, 3)") and ck.decide("A n. $run(2*n + 7, 0)")
assert ck.max("E n. $run(n, L)") == 2
assert ck.min("$run(n, 2) & n > 20") == 21 and ck.witness("$run(n, 2) & n > 20")["n"] in (21, 25, 26, 29)
print("known theorems ok  (largest intermediate automaton %d states)" % ck.peak)

# ---- 3. random formulas with bounded quantifiers against brute force -----------------------------------------------
VARS = ["x", "y", "z"]


def rterm(vs, small=False):
    r = rng.random()
    v = rng.choice(vs)
    if r < 0.35:
        return v
    if r < 0.6:
        return "%s + %d" % (v, rng.randrange(1, 4))
    if small:
        return str(rng.randrange(0, 5))
    if r < 0.7:
        return "%s - %d" % (v, rng.randrange(1, 3))
    if r < 0.8:
        return "%d*%s" % (rng.randrange(2, 4), v)
    if r < 0.9:
        return "%s + %s" % (v, rng.choice(vs))
    return str(rng.randrange(0, 6))


def rformula(vs, depth, names):
    r = rng.random()
    if depth == 0 or r < 0.25:
        if rng.random() < 0.5:
            return "%s %s %s" % (rterm(vs), rng.choice(["=", "<", "<=", "!=", ">", ">="]), rterm(vs))
        a, b = rng.choice(names), rng.choice(names)
        if rng.random() < 0.25:
            return "W[%s, %s] %s %d" % (rterm(vs), rterm(vs), rng.choice(["=", "!="]), rng.randrange(0, 2))
        if rng.random() < 0.5:
            return "%s[%s] %s %d" % (a, rterm(vs), rng.choice(["=", "!=", "<", ">="]), rng.randrange(0, 3))
        return "%s[%s] %s %s[%s]" % (a, rterm(vs), rng.choice(["=", "!=", "<", "<="]), b, rterm(vs))
    if r < 0.35:
        return "~(%s)" % rformula(vs, depth - 1, names)
    if r < 0.7:
        op = rng.choice(["&", "|", "->", "<->"])
        return "(%s) %s (%s)" % (rformula(vs, depth - 1, names), op, rformula(vs, depth - 1, names))
    q = rng.choice(["E", "A"])
    new = "q%d" % depth
    return "(%s %s %s %s. %s)" % (q, new, rng.choice(["<", "<="]), rterm(vs, small=True),
                                  rformula(vs + [new], depth - 1, names))


count = 0
for trial in range(200):
    k = rng.choice([2, 2, 3])
    seqs = {"S": rand_seq(k, rng.randrange(1, 5), [0, 1, 2]), "U": rand_seq(k, rng.randrange(1, 4), [0, 1]),
            "W": rand_seq(k, rng.randrange(1, 4), [0, 1], dim=2)}
    c2 = Checker(k)
    for nm, s in seqs.items():
        c2.add_seq(nm, s)
    vs = VARS[:rng.randrange(1, 3)]
    text = rformula(vs, 3, ["S", "U"])
    f = parse(text)
    A = c2.compile(f)
    fv = sorted(free_vars(f))
    assert set(A.vars) <= set(fv), (text, A.vars)
    lim = 9 if len(fv) > 1 else 14
    import itertools
    for vals in itertools.product(range(lim), repeat=len(fv)):
        env = dict(zip(fv, vals))
        want = brute(f, env, seqs, 40)
        got = A.accepts(**{v: env[v] for v in A.vars})
        assert want == got, (seed, text, env, want, got)
        count += 1
print("random bounded formulas ok  (%d evaluations, sequences of dimension 1 and 2)" % count)

# ---- 4. set queries against brute force -----------------------------------------------------------------------------
for trial in range(60):
    k = rng.choice([2, 3])
    S = set(rng.sample(range(300), rng.randrange(0, 6)))
    A = D.const_dfa(k, "n", -1)
    for x in S:
        A = D.disj(A, D.const_dfa(k, "n", x))
    assert A.is_finite() and A.max() == (max(S) if S else None) and A.min() == (min(S) if S else None)
    assert A.members(300) == sorted(S)
    B = D.complement(A)
    assert not B.is_finite() and B.max() == float("inf")
    assert B.min() == min(x for x in range(400) if x not in S)
    c2 = Checker(k)
    a, b, c = rng.randrange(1, 5), rng.randrange(0, 9), rng.randrange(0, 60)
    M = c2.compile("E m. n = %d*m + %d & n <= %d" % (a, b, c))
    want = [x for x in range(c + 1) if x >= b and (x - b) % a == 0]
    assert M.members(100) == want and M.max() == (max(want) if want else None) and M.min() == (min(want) if want else None)
print("set queries ok")

# ---- 5. transducers, running sums, guessing, lsd conversion -----------------------------------------------------------
for trial in range(150):
    k = rng.choice([2, 2, 3, 4])
    s = rand_seq(k, rng.randrange(1, 7), [0, 1, 2])
    nt = rng.randrange(1, 6)
    tab = {(t, a): rng.randrange(nt) for t in range(nt) for a in range(3)}
    otab = {(t, a): rng.randrange(4) for t in range(nt) for a in range(3)}
    y = s.transduce(0, lambda t, a: tab[t, a], lambda t, a: otab[t, a])
    NN = 700
    x = s.prefix(NN)
    t, want = 0, []
    for a in x:
        want.append(otab[t, a])
        t = tab[t, a]
    assert y.prefix(NN) == want, (seed, trial)
    m = rng.randrange(2, 5)
    acc, want = 0, []
    for a in x:
        acc = (acc + a) % m
        want.append(acc)
    assert s.running_sum(m).prefix(NN) == want
    assert s.running_sum(m, inclusive=False).prefix(NN) == [0] + want[:-1]
    c = rng.randrange(0, 9)
    assert s.shift(c).prefix(NN - 10) == x[c:][:NN - 10]
for trial in range(40):
    k = rng.choice([2, 3])
    s = rand_seq(k, rng.randrange(1, 5), [0, 1]).normalized()
    g, info = AutSeq.guess(s.prefix(200000), k)
    assert g.same_as(s), (seed, trial, info)
    # the same automaton read least significant digit first is another sequence; convert and compare by evaluation
    r = AutSeq.from_lsd(k, s.delta, s.out, s.init)

    def lsd_eval(n):
        q = s.init
        while n:
            q = s.delta[q][n % k]
            n //= k
        return s.out[q]
    assert r.prefix(500) == [lsd_eval(n) for n in range(500)]
try:
    AutSeq.guess([(n * n) % 7 % 2 for n in range(40)], 2)
    raise AssertionError("guess accepted too little data")
except ValueError:
    pass
print("transducers, running sums, shifts, guessing ok")

# ---- 6. longest runs and factors: direct algorithm, first-order route, brute force --------------------------------------
assert max_run(T, 1) == (2, 1) and max_run(RS, 0)[0] == 4 and max_run(T, 7) == (0, None)
assert max_run(AutSeq.periodic(2, [1], [0, 1, 0]), 1) == (float("inf"), None)
nfo = nlate = 0
for trial in range(300):
    k = rng.choice([2, 2, 3])
    s = rand_seq(k, rng.randrange(1, 9), [0, 1, 1])
    L, start = max_run(s, 1)
    NN = 20000
    w = s.prefix(NN)
    bl, bs = brute_run(w, lambda v: v == 1)
    if L == float("inf"):
        assert bl > 200, (seed, trial, bl)
    else:
        assert L == bl or (L > bl and start + L > NN), (seed, trial, L, start, bl, bs)
        if L:
            assert all(s[start + i] == 1 for i in range(L)) and s[start + L] != 1 and (start == 0 or s[start - 1] != 1)
    if trial < 60:
        c2 = Checker(k).add_seq("S", s)
        got = c2.max("E n. A i < L. S[n+i] = 1")
        assert got == L, (seed, trial, got, L)
        nfo += 1
    if trial < 100:
        for Lf in (1, 2, 3, 5, 8):
            F = factors(s, Lf)
            B = {tuple(w[i:i + Lf]) for i in range(NN - Lf)}
            assert F >= B, (seed, trial, Lf, len(F), len(B))
            for u in F - B:         # a factor first seen beyond the brute-force prefix: locate it with a formula
                c3 = Checker(k).add_seq("S", s)
                pos = c3.min(" & ".join("S[n+%d] = %d" % (i, a) for i, a in enumerate(u)))
                assert pos is not None and pos >= NN - Lf and all(s[pos + i] == a for i, a in enumerate(u)), (seed, trial, u)
                nlate += 1
assert occurs(T, [0, 1, 1, 0, 1]) and not occurs(T, [0, 0, 0]) and len(factors(T, 10)) == 28   # subword complexity
print("longest runs and factors ok  (%d also through formulas, %d late factors located)" % (nfo, nlate))
print("autoseq self test ok  (seed %d, %.0f s)" % (seed, time.time() - t0))
