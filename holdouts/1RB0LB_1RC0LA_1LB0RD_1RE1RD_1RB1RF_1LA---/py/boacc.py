"""py/oacc.py of holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD (the exact accelerator of the c1..c4 counter)
ported to the counter of 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA--- (b1) and 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC--- (b2)
(14 December 2026).  Only the counter rule differs; everything else (symbolic sweeps of py/cdigits.py through
py/caccel.py, splices of long T runs, cycles of shapes) is the same code.

The counter rule of this folder's digit model, measured on symbolic sweeps (`rule` below checks it).  Places are
numbered from the head's end (place 0 is the digit next to the last run L).  A sweep whose carry chain is places
0..q-1 (all T) and whose stop is place q (Z or O):
    the chain becomes Z, the stop digit goes up by one;
    the last run L gains 2;
    the stop takes f blocks from the run below it (place q-1, or L when q = 0): f = 1 on a Z, 2 on an O;
    steps = sum over the chain of (12 r + 16) + 12 L + 20, less 2 on an O    (runs before the sweep).
(The b1/b2 README writes the same rule from the far end: "takes f(d_s) blocks from the run of s+1".)

    python3 py/boacc.py rule [b2]                       the rule against symbolic sweeps on random blocks
    python3 py/boacc.py test STATE.txt SWEEPS [b2]      jumps and cycles against plain sweeps, states and steps
    python3 py/boacc.py run STATE.txt SECONDS OUT.txt [b2]

Result (14 December 2026): the rule and the jumps are right (checked against plain sweeps; use OJTHR=3), and with
them about 94% of the sweeps at 2e261 are jumped, but that does not move the step count: below the big digits the
low system is a nested counter whose levels drain and re-form, so the shapes never repeat and a sweep is still the
unit of work.  py/lean.py, which jumps whole periods of the low system, is the right tool for these machines; from
this file it uses `splice` for the carry that runs through every digit at the end of a counter cycle.
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import caccel as C  # noqa: E402

THR = int(os.environ.get('OTHR', 64))
LMIN = int(os.environ.get('OLMIN', 64))   # shortest last run for the closed-form counter rule
JTHR = int(os.environ.get('OJTHR', THR))   # runs kept >= JTHR inside closed-form jumps (the counter rule needs >= 1)
PMAX = int(os.environ.get('OPMAX', 200000))       # longest period looked for, in macro steps
MAXM = int(os.environ['OMAXM']) if os.environ.get('OMAXM') else None  # at most this many periods per cycle jump (tests)
from operator import add, mul  # noqa: E402
VAL = {'Z': 0, 'O': 1, 'T': 2}
WALL = 'ZOT'
STATS = {'sweeps': 0, 'jumps': 0, 'jumped_sweeps': 0, 'cycles': 0, 'cycle_sweeps': 0}


# ---------------------------------------------------------------- 1. the counter rule in closed form
class Tr:
    """runs (L, r_0 .. r_{D-1}) -> runs + d; steps = a + b . runs (runs at the start); n increments."""
    __slots__ = ('d', 'a', 'b', 'n')

    def __init__(self, d, a, b, n):
        self.d, self.a, self.b, self.n = d, a, b, n

    def then(self, o):
        m = max(len(self.d), len(o.d))
        d1 = self.d + [0] * (m - len(self.d))
        b1 = self.b + [0] * (m - len(self.b))
        d2 = o.d + [0] * (m - len(o.d))
        b2 = o.b + [0] * (m - len(o.b))
        return Tr(list(map(add, d1, d2)), self.a + o.a + sum(map(mul, b2, d1)), list(map(add, b1, b2)),
                  self.n + o.n)


# the generator: L gains PG per increment, which costs PA + PB * L besides the chain (plain sweeps: 2, 20, 12)
PG, PA, PB = 2, 20, 12


def single(q, dq):
    """One increment with stop at place q (digit dq in {0, 1}), chain places 0..q-1.  Vector index 0 is L, 1 + p is
    the run of place p; the stop takes 1 + dq blocks from index q (place q - 1, or L for q = 0)."""
    m = q + 2
    d = [0] * m
    b = [0] * m
    b[0] = 12
    for p in range(q):
        b[1 + p] = 12
    d[0] += 2
    d[q] -= 1 + dq
    return Tr(d, 16 * q + 20 - 2 * dq, b, 1)


_INNER = {0: Tr([0], 0, [0], 0)}


def inner(p):
    """places 0..p-1 from all Z to all T: 3^p - 1 increments."""
    k = p
    while k not in _INNER:     # built bottom-up: a fresh process may need p ~ 10^3 at once (no deep recursion)
        k -= 1
    while k < p:
        x = _INNER[k]
        _INNER[k + 1] = x.then(single(k, 0)).then(x).then(single(k, 1)).then(x)
        k += 1
    return _INNER[p]


def advance(dig, K):
    """dig: digit values by place (0 = least significant), changed in place; K increments, none of which carries
    out of the block.  Returns the composed Tr."""
    tr = Tr([0], 0, [0], 0)
    D = len(dig)
    while K > 0:
        tz = 0
        while tz < D and dig[tz] == 0:
            tz += 1
        p = tz
        while p > 0 and 3 ** p - 1 > K:
            p -= 1
        if p > 0 and 3 ** p - 1 == K:
            tr = tr.then(inner(p))
            for i in range(p):
                dig[i] = 2
            return tr
        while p > 0 and 3 ** p > K:
            p -= 1
        tr = tr.then(inner(p))
        for i in range(p):
            dig[i] = 2
        q = 0
        while q < D and dig[q] == 2:
            q += 1
        if q >= D:
            raise RuntimeError('carry out of the block')
        tr = tr.then(single(q, dig[q]))
        for i in range(q):
            dig[i] = 0
        dig[q] += 1
        K -= 3 ** p
    return tr


def block(st):
    """(D, index of the block's top digit) of the bottom block (see the module text)."""
    digits = st[1]
    n = len(digits)
    D = 0
    while D < n - 1 and digits[n - 1 - D][0] in WALL and digits[n - 1 - D][1] >= JTHR:
        D += 1
    return D


def _try(digits, last, D, K):
    n = len(digits)
    dig = [VAL[digits[n - 1 - p][0]] for p in range(D)]
    tr = advance(dig, K)
    R = [last] + [digits[n - 1 - p][1] for p in range(D)]
    d = tr.d + [0] * (D + 1 - len(tr.d))
    b = tr.b + [0] * (D + 1 - len(tr.b))
    R2 = [x + y for x, y in zip(R, d)]
    return dig, R2, tr.a + sum(x * y for x, y in zip(b, R)), tr.n


def _cnt(lo, hi, dig, r):
    """#{t in lo+1..hi: (dig + t - 1) % 3 == r} (arrivals t at a place holding dig before the first)."""
    def upto(m):       # t in 1..m
        if m <= 0:
            return 0
        first = (r - dig) % 3 + 1          # smallest t >= 1 with (dig + t - 1) % 3 == r
        return 0 if m < first else (m - first) // 3 + 1
    return upto(hi) - upto(lo)


def fast_runs(digits, last, D, K):
    """The runs (L, r_0 .. r_{D-1}) after K increments inside the bottom block, in O(D) operations (the run
    changes of `single` counted per place: an arrival that finds place i at 0 (1) takes 1 (2) blocks from place
    i - 1, or from L for i = 0; L gains two per increment).  Same as _try's runs."""
    n = len(digits)
    dig = [VAL[digits[n - 1 - p][0]] for p in range(D)]
    R = [last + PG * K] + [digits[n - 1 - p][1] for p in range(D)]
    u, pw = 0, 1
    for i in range(D):
        A = (u + K) // pw          # arrivals at place i
        R[i] -= _cnt(0, A, dig[i], 0) + 2 * _cnt(0, A, dig[i], 1)     # place i - 1, or L for i = 0
        u += dig[i] * pw
        pw *= 3
    return R


def _prog(v0, K, m, res):
    """t in 1..K with (v0 + t) % m == res % m: (first, count)."""
    t0 = (res - v0 - 1) % m + 1
    return t0, (0 if t0 > K else (K - t0) // m + 1)


def fast_try(digits, last, D, K):
    """Same as _try(digits, last, D, K) in O(D) big-int operations: the K increments' runs (fast_runs), digits, and
    step count summed in closed form over the arithmetic progressions of increment times at which each place is in
    the carry chain, gains or loses a block (see the counter rule in `single`)."""
    n = len(digits)
    dig = [VAL[digits[n - 1 - p][0]] for p in range(D)]
    r = [digits[n - 1 - p][1] for p in range(D)]
    v0 = 0
    pw = 1
    for i in range(D):
        v0 += dig[i] * pw
        pw *= 3
    # sum of q (chain lengths): t with 3^j | v0 + t, j = 1..D
    sq = 0
    m = 3
    for j in range(1, D + 1):
        sq += _prog(v0, K, m, 0)[1]
        m *= 3
    # sum of L before each increment: L0 + 2 (t - 1) - sum over s < t of what increment s took from L (1 when
    # place 0 was 0 before it: (v0 + s) % 3 == 1; 2 when it was 1: (v0 + s) % 3 == 2)
    e1, n1 = _prog(v0, K, 3, 1)
    e2, n2 = _prog(v0, K, 3, 2)
    sL = (K * last + PG * K * (K - 1) // 2 - (n1 * K - (n1 * e1 + 3 * n1 * (n1 - 1) // 2))
          - 2 * (n2 * K - (n2 * e2 + 3 * n2 * (n2 - 1) // 2)))
    nO = 0                        # increments whose stop is an O: (v0 + t) = 2 * 3^j mod 3^(j+1)
    m = 1
    for j in range(D):
        nO += _prog(v0, K, 3 * m, 2 * m)[1]
        m *= 3
    # sum over places of the runs crossed as chain digits
    sR = 0
    mp = 1                        # 3^p
    for p in range(D):
        m = 3 * mp
        c0, nc = _prog(v0, K, m, 0)
        if nc:
            tot = r[p] * nc

            def after(a0, ma, na):    # sum over s = a0 + k ma (k < na) of #{t in C: t > s}
                if na == 0:
                    return 0
                f = (a0 - c0) // m + 1                # 0 when -m < a0 - c0 < 0
                return na * nc - (na * f + (ma // m) * na * (na - 1) // 2)
            g1, n1_ = _prog(v0, K, 3 * m, m)         # stop at p + 1 on a Z: place p loses 1
            g2, n2_ = _prog(v0, K, 3 * m, 2 * m)     # stop at p + 1 on an O: place p loses 2
            tot -= after(g1, 3 * m, n1_) + 2 * after(g2, 3 * m, n2_)
            sR += tot
        mp = m
    steps = PA * K + 16 * sq + PB * sL + 12 * sR - 2 * nO
    v = v0 + K
    dig2 = []
    for i in range(D):
        v, d = divmod(v, 3)
        dig2.append(d)
    return dig2, fast_runs(digits, last, D, K), steps, K


def runs_ok(digits, D, Kmax):
    """f(K) = (min(fast_runs(digits, ., D, K)[1:]) >= JTHR) for 0 <= K <= Kmax, evaluating only the places that can
    fall below JTHR by Kmax.  Place i loses 1 or 2 blocks per arrival at place i + 1 that finds it at 0 or 1, so at
    most 3 (A_(i+1)(K) // 3 + 1) after K increments, A_j(K) = (u_j + K) // 3^j the arrivals at j; a place whose
    bound at Kmax is >= JTHR is >= JTHR for every K <= Kmax and is left out.  Runs only fall, so f is monotone.
    The others are evaluated exactly as in fast_runs.  (Place D - 1 never loses: no stop leaves the block.)"""
    n = len(digits)
    dig = [VAL[digits[n - 1 - p][0]] for p in range(D)]
    r = [digits[n - 1 - p][1] for p in range(D)]
    us, pws = [], []
    u, pw = 0, 1
    for i in range(D):
        us.append(u)
        pws.append(pw)
        u += dig[i] * pw
        pw *= 3
    cand = [i for i in range(D - 1) if r[i] - 3 * ((us[i + 1] + Kmax) // pws[i + 1] // 3 + 1) < JTHR]

    def f(K):
        for i in cand:
            A = (us[i + 1] + K) // pws[i + 1]
            R = r[i] - _cnt(0, A, dig[i + 1], 0) - 2 * _cnt(0, A, dig[i + 1], 1)
            if R < JTHR:
                return False
        return True
    return f


def jump(st):
    """The macro step to just before the carry out of the bottom block ('j'), or, if a run of the block would fall
    below THR before that, the longest jump that keeps every run >= THR ('p'), or None.  Runs move by at most 1
    against their trend inside a jump, so a run >= THR at both ends stays >= THR - 1 in between.
    Returns (state, steps, sweeps, kind)."""
    ctx, digits, last, end = st
    if last < LMIN:
        return None    # b1/b2: with a short last run the sweep is not a plain increment (found at L = 8)
    D = block(st)
    if D < 1:
        return None
    n = len(digits)
    dig = [VAL[digits[n - 1 - p][0]] for p in range(D)]
    v = sum(x * 3 ** p for p, x in enumerate(dig))
    K = 3 ** D - 1 - v
    if K < 2:
        return None
    kind = 'j'
    dig2, R2, steps, nsw = fast_try(digits, last, D, K)
    if min(R2[1:]) < JTHR:
        kind = 'p'
        lo, hi = 0, K          # f(lo) ok, f(hi) not
        ok = runs_ok(digits, D, K)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid):
                lo = mid
            else:
                hi = mid
        if lo < 2:
            return None
        dig2, R2, steps, nsw = fast_try(digits, last, D, lo)
    nd = list(digits[:n - D]) + [(WALL[dig2[p]], R2[1 + p]) for p in reversed(range(D))]
    return (ctx, nd, R2[0], end), steps, nsw, kind


# ---------------------------------------------------------------- 1b. the generator at the head's end
# In b1/b2 the head's end is not a plain counter block: below a big digit N sits a small gadget S (a few walls and
# short runs, and the last run L), and S runs a loop of P sweeps (36 at 2e261) after which one carry leaves N into
# the counter U above it and S is back where it started.  So one loop is one increment of U, with N in the role of
# L: N gains g blocks per loop (less what the stop takes from it when U's chain is empty), and the loop costs
# A + B * N steps besides U's chain and stop (12 r + 16 per chain digit, 2 less on an O).  A loop is learned once
# per shape of S (`grecord`: its sweeps are real, so learning costs nothing but one extra loop with N + 1, for B),
# and every later exact loop of a learned shape is compared with it.  Then K loops are one closed-form jump of U,
# exactly as for the plain counter (PG, PA, PB = g, A, B).
NBIG = int(os.environ.get('ONBIG', 200))
GMAX = int(os.environ.get('OGMAX', 20000))     # longest loop looked for, in sweeps
GCACHE = {}
STATS.update(gjumps=0, gloops=0, glearn=0)


SMAX = int(os.environ.get('OSMAX', 16))       # a generator's gadget S has at most this many digits


def gcands(st):
    """Split points i (N = digits[i], run >= NBIG; S = the digits below it, at most SMAX of them), outermost first."""
    d = st[1]
    n = len(d)
    return [i for i in range(max(0, n - 1 - SMAX), n) if d[i][1] >= NBIG]


def gsig(st, i):
    d = st[1]
    return (st[0], d[i][0], tuple(d[i + 1:]), st[2], st[3])


def uinc(U):
    """U (digits above N, far end first) after one increment of its counter from below, or None if the chain
    leaves U or meets a wall that is not Z/O/T.  Returns (U2, chain cost, f taken from N)."""
    U2 = list(U)
    q = 0
    n = len(U)
    while q < n and U[n - 1 - q][0] == 'T':
        q += 1
    if q >= n or U[n - 1 - q][0] not in 'ZO':
        return None
    dq = VAL[U[n - 1 - q][0]]
    cost = sum(12 * U[n - 1 - p][1] + 16 for p in range(q)) - 2 * dq
    for p in range(q):
        U2[n - 1 - p] = ('Z', U[n - 1 - p][1])
    U2[n - 1 - q] = (WALL[dq + 1], U[n - 1 - q][1])
    fN = 0
    if q >= 1:
        w, r = U2[n - q]
        U2[n - q] = (w, r - 1 - dq)
    else:
        fN = 1 + dq
    return U2, cost, fN


SEEN = {}
SEENMAX = int(os.environ.get('OSEENMAX', 5000))


def grecord(st, T, n):
    """After each macro step: if the bottom S below some big digit N recurs exactly, with one increment of the
    counter above N in between, the stretch is a loop of S (learned, or checked against what was learned)."""
    for i in gcands(st):
        sig = gsig(st, i)
        prev = SEEN.get(sig)
        if len(SEEN) > SEENMAX:
            SEEN.clear()
        SEEN[sig] = (st, T, n, i)
        if prev is None:
            continue
        st0, T0, n0, i0 = prev
        u = uinc(st0[1][:i0])
        if u is None or u[0] != st[1][:i]:
            continue
        U2, cost, fN = u
        N0, N1 = st0[1][i0][1], st[1][i][1]
        P, dT, g = n - n0, T - T0, N1 - N0 + fN
        have = GCACHE.get(sig)
        if have is not None:
            if (P, g, dT) != (have[0], have[1], have[2] + have[3] * N0 + cost):
                raise C.Fail('generator loop changed: P %d g %d steps %d against %s' % (P, g, dT, have[:2]))
            STATS['gloops'] += 1
            continue
        # learn: the same loop with N + 1 gives B
        d = list(st0[1])
        d[i0] = (d[i0][0], N0 + 1)
        s3, T3, n3 = (st0[0], d, st0[2], st0[3]), 0, 0
        while n3 < P:
            s3, c, k, _ = macro(s3, False)
            T3 += c
            n3 += k
        if n3 == P and gsig(s3, i0) == sig and s3[1][:i0] == st[1][:i] and s3[1][i0][1] == N1 + 1:
            B = T3 - dT
            GCACHE[sig] = (P, g, dT - cost - B * N0, B)
            STATS['glearn'] += 1


GLAST = [None]


def gjump(st):
    global PG, PA, PB
    for i in gcands(st):
        have = GCACHE.get(gsig(st, i))
        if have is None:
            continue
        P, g, A, B = have
        if g < 1:
            continue
        ctx, d, last, end = st
        PG, PA, PB = g, A, B
        try:
            r = jump((ctx, d[:i], d[i][1], end))
        finally:
            PG, PA, PB = 2, 20, 12
        if r is None:
            continue
        (c2, nd, N2, e2), steps, K, kind = r
        STATS['gjumps'] += 1
        GLAST[0] = i
        return (ctx, nd + [(d[i][0], N2)] + d[i + 1:], last, end), steps, K * P, 'G' if kind == 'j' else 'H'
    return None

SPLICE = int(os.environ.get('OSPLICE', 6))   # chains of at least this many T digits are spliced (0: never)
STATS['spliced'] = 0
GEN = int(os.environ.get('OGEN', 1))
PCYC = int(os.environ.get('OPCYC', 1))   # cycles through partial jumps (see try_cycle)


def _chain_len(digits):
    n = len(digits)
    j = 0
    while j < n and digits[n - 1 - j][0] == 'T':
        j += 1
    return j


def _insert_positions(dprev, dk):
    """[q : dk[:q] + dk[q + 1:] == dprev] (len(dk) == len(dprev) + 1), in O(len): with P the common prefix and S
    the common suffix of dk and dprev, the condition is dk[:q] == dprev[:q] (q <= P) and dk[q + 1:] == dprev[q:]
    (q >= len(dk) - 1 - S)."""
    m = len(dprev)
    P = 0
    while P < m and dk[P] == dprev[P]:
        P += 1
    S = 0
    while S < m and dk[-1 - S] == dprev[-1 - S]:
        S += 1
    return list(range(max(0, len(dk) - 1 - S), min(P, m) + 1))


def splice(st, keep=2, ncut=4, run=None):
    """A sweep across a long run of T digits, without running the whole run symbolically.

    run = (a, b): digits[a:b] are all T (default: the carry chain at the head's end).  Each sweep crosses every
    digit; T digits are crossed generically (fwdChain / retChain in lean/Chain.lean of the mirror machine: as a
    carry chain each costs 10 * run + 28 steps and becomes a Z digit with the same run), and a carry that passes a
    gadget in the middle can run up through a long run of T digits too.  The cost per digit and what each digit
    becomes are not assumed: they are measured.  Keep the top keep, keep + 1, ..., keep + ncut - 1 digits of the run
    (cuts, nearest the far end), drop the rest, and sweep each cut symbolically.  Each cut must give the previous
    one's result with one more digit (the extra kept digit, the same wall every time, its run changed by the same
    constant c) inserted just past the previous extra digit, and the step counts must differ by a * run + b with
    one (a, b) for all cuts.  Then the dropped digits go in the same way.  If the cuts do not agree, return None
    (the caller sweeps the whole state)."""
    ctx, digits, last, end = st
    n = len(digits)
    if run is None:
        run = (n - _chain_len(digits), n)
    a, b = run
    drop = (b - a) - keep - ncut + 1        # digits[b - drop:b] are dropped
    if drop < 1:
        return None
    base = b - drop - (ncut - 1)            # cut k keeps digits[:base + k] and digits[b:]
    outs = []
    for k in range(ncut):
        o, sk = C.sweep_sym((ctx, digits[:base + k] + digits[b:], last, end), True)
        outs.append((o, sk))
    o0 = outs[0][0]
    if any(o[0] != o0[0] or o[2] != o0[2] or o[3] != o0[3] for o, _ in outs):
        return None
    ex = [digits[base + k - 1] for k in range(1, ncut)]
    pos, cs, ds, ws = [], [], [], []
    for k in range(1, ncut):
        dprev, dk = outs[k - 1][0][1], outs[k][0][1]
        if len(dk) != len(dprev) + 1:
            return None
        ps = _insert_positions(dprev, dk)
        if len(ps) != 1:
            ps = [q for q in ps if not pos or q == pos[-1] + 1]
            if len(ps) != 1:
                return None
        pos.append(ps[0])
        ws.append(dk[ps[0]][0])
        cs.append(dk[ps[0]][1] - ex[k - 1][1])
        ds.append(outs[k][1] - outs[k - 1][1])
    if len(set(cs)) != 1 or len(set(ws)) != 1 or any(pos[i + 1] != pos[i] + 1 for i in range(len(pos) - 1)):
        return None
    rs = [r for w, r in ex]
    if rs[0] == rs[1]:
        return None
    a_, rem = divmod(ds[1] - ds[0], rs[1] - rs[0])
    if rem:
        return None
    b_ = ds[0] - a_ * rs[0]
    if any(dd != a_ * r + b_ for dd, r in zip(ds, rs)):
        return None
    c, w2 = cs[0], ws[0]
    last_o, last_s = outs[-1]
    p = pos[-1]
    dropped = [(w2, r + c) for w, r in digits[b - drop:b]]
    nd = last_o[1][:p + 1] + dropped + last_o[1][p + 1:]
    steps = last_s + sum(a_ * r + b_ for w, r in digits[b - drop:b])
    STATS['spliced'] += 1
    return (last_o[0], C.SPEC.canon_digits(nd), last_o[2], last_o[3]), steps


def _longest_t_run(digits):
    best, i, n = (0, 0), 0, len(digits)
    while i < n:
        if digits[i][0] == 'T':
            j = i
            while j < n and digits[j][0] == 'T':
                j += 1
            if j - i > best[1] - best[0]:
                best = (i, j)
            i = j
        else:
            i += 1
    return best


def sweep(st):
    if SPLICE and _chain_len(st[1]) >= SPLICE:
        r = splice(st)
        if r is not None:
            return r
    elif SPLICE:
        a, b = _longest_t_run(st[1])
        if b - a >= SPLICE + 4:
            r = splice(st, run=(a, b))
            if r is not None:
                return r
    r = C.sweep_sym(st, True)
    return r[0], r[1]


def macro(st, gen=True):
    """(state, steps, sweeps, kind)"""
    j = jump(st)
    if j:
        return j
    if GEN and gen:
        j = gjump(st)
        if j:
            return j
    s2, s = sweep(st)
    return s2, s, 1, 's'


# ---------------------------------------------------------------- 2. cycles
def shape(st):
    ctx, digits, last, end = st
    return (ctx, end, tuple((w, r if r < THR else (-1 if r < NBIG else -2)) for w, r in digits),
            last if last < THR else (-1 if last < NBIG else -2))


def runs(st):
    return [r for _, r in st[1]] + [st[2]]


class Engine:
    def __init__(self, st, T, sweeps):
        self.st, self.T, self.n = st, T, sweeps
        self.reset()

    def reset(self):
        self.hist = []          # (shape hash, state, steps, sweeps) before each macro step
        self.seen = {}

    def step(self):
        st = self.st
        h = hash(shape(st))
        if self.hist and self.hist[-1][4] in ('p', 'H') and not PCYC:
            h = ('p', len(self.hist))          # no cycle runs through a partial jump
        self.hist.append([h, st, self.T, self.n, None, None])
        k = len(self.hist) - 1
        prev = self.seen.get(h)
        self.seen[h] = k
        if prev is not None and self.try_cycle(prev, k):
            return 'c'
        GLAST[0] = None
        s2, s, nsw, kind = macro(st)
        self.hist[-1][4] = kind
        self.hist[-1][5] = GLAST[0]
        if len(self.hist) > 2 * PMAX + 2:
            self.reset()
        self.st, self.T, self.n = s2, self.T + s, self.n + nsw
        if GEN:
            grecord(self.st, self.T, self.n)
        if kind in 'jpGH':
            STATS['jumps'] += 1
            STATS['jumped_sweeps'] += nsw
        else:
            STATS['sweeps'] += 1
        return kind

    def try_cycle(self, i, k):
        P = k - i
        if i - P < 0:
            return False
        H = self.hist
        if any(H[i - P + t][0] != H[i + t][0] for t in range(P + 1)):
            return False
        # two periods [i-P, i] and [i, k]; same shapes.  Per phase t, the change of every run over one period.
        lim = None
        for t in range(P):
            a, b = runs(H[i - P + t][1]), runs(H[i + t][1])
            if len(a) != len(b):
                return False
            for x, y in zip(a, b):
                dd = y - x
                if x < THR:
                    if dd:
                        return False
                    continue
                if dd < 0:
                    # phase t of period m (m = 0 is H[i+t]) has y + m*dd >= THR
                    mm = (y - THR) // (-dd)
                    lim = mm if lim is None else min(lim, mm)
        # b1/b2 (PCYC): partial jumps ('p', 'H') and generator jumps inside a period.  A partial jump stops where a
        # run would fall below JTHR; that run ends below THR, so it is constant from period to period (checked
        # above) and is required here to be constant at the jump's start too, so every later period makes the same
        # jump.  A generator jump looks its loop up by N's wall and the exact digits below N, so those must not
        # change either.  Runs must also stay on their side of NBIG (the generator's choice of N depends on it).
        for t in range(P):
            kind, gi = H[i + t][4], H[i + t][5]
            a0, b0 = runs(H[i - P + t][1]), runs(H[i + t][1])
            a1, b1 = runs(H[i - P + t + 1][1]), runs(H[i + t + 1][1])
            for x, y in zip(a0, b0):
                dd = y - x
                if dd and THR <= x < NBIG <= y or dd and y < NBIG <= x:
                    return False
                if dd > 0 and y < NBIG:
                    mm = (NBIG - 1 - y) // dd
                    lim = mm if lim is None else min(lim, mm)
                elif dd < 0 and x >= NBIG:
                    mm = (y - NBIG) // (-dd)
                    lim = mm if lim is None else min(lim, mm)
            if kind in ('p', 'H'):
                if any(y1 < THR and x0 != y0 for x0, y0, y1 in zip(a0, b0, b1)):
                    return False
            if kind in ('G', 'H'):
                if gi is None or a0[gi + 1:] != b0[gi + 1:]:
                    return False
        a, b = runs(H[i][1]), runs(H[k][1])
        if any(x < THR and x != y for x, y in zip(a, b)):
            return False
        # M more periods from H[k]: phase t of period j (j = 1..M, period 0 = [i,k]) is y + j*dd >= THR
        if lim is None:
            # no run of the period ever decreases: the period repeats for ever
            raise SystemExit('PERIOD WITHOUT END at %d sweeps, step %d: %s' % (self.n, self.T, C.DG.show(self.st)))
        M = lim - 1
        if MAXM is not None:
            M = min(M, MAXM)
        if M < 2:
            return False
        s0 = H[i][2] - H[i - P][2]
        s1 = H[k][2] - H[i][2] if k < len(H) else None
        s1 = self.T - H[i][2]
        n1 = self.n - H[i][3]
        n0 = H[i][3] - H[i - P][3]
        if n1 != n0:
            return False
        ds = s1 - s0
        # periods j = 1..M after the current one cost s1 + j*ds
        steps = M * s1 + ds * M * (M + 1) // 2
        ctx, digits, last, end = self.st
        d_runs = [y - x for x, y in zip(a, b)]
        cur = runs(self.st)
        new = [c + M * dd for c, dd in zip(cur, d_runs)]
        self.st = (ctx, [(w, r) for (w, _), r in zip(digits, new[:-1])], new[-1], end)
        self.T += steps
        self.n += M * n1
        STATS['cycles'] += 1
        STATS['cycle_sweeps'] += M * n1
        self.reset()
        return True


# ---------------------------------------------------------------- the rule against symbolic sweeps
def rule(n=200, seed=1):
    """Random blocks of Z/O/T digits (runs 20..80) under the far end of a real state: one symbolic sweep each
    against `single`, and random K-increment jumps (fast_try against plain sweeps)."""
    import random
    import re
    rnd = random.Random(seed)
    which = os.environ['BMACH']
    l = [x for x in open(os.path.join(HERE, '..', 'data', '%s_lean_last.txt' % which)) if x.strip()][-1].split()
    dig = [(m.group(2), int(m.group(1))) for m in (re.match(r'^\[(\d+)\](\w+)$', t) for t in l[2:-2])]
    C.register((False, dig, int(l[-2][1:-1]), l[-1]))
    head = dig[:12]
    bad = 0
    for it in range(n):
        D = rnd.randint(1, 7)
        blk = [(rnd.choice('ZOT'), rnd.randint(20, 80)) for _ in range(D)]
        if all(w == 'T' for w, _ in blk):
            continue
        L = rnd.randint(20, 80)
        st = (False, head + blk, L, l[-1])
        o, s = C.sweep_sym(st, True)[:2]
        dig2 = [VAL[w] for w, _ in reversed(blk)]
        q = 0
        while dig2[q] == 2:
            q += 1
        tr = single(q, dig2[q])
        R = [L] + [r for _, r in reversed(blk)]
        d = tr.d + [0] * (len(R) - len(tr.d))
        b = tr.b + [0] * (len(R) - len(tr.b))
        R2 = [x + y for x, y in zip(R, d)]
        pred_steps = tr.a + sum(x * y for x, y in zip(b, R))
        ok = o[2] == R2[0] and [r for _, r in o[1][12:]] == list(reversed(R2[1:])) and s == pred_steps
        if not ok:
            bad += 1
            print('RULE MISMATCH', blk, L, '->', o[1][12:], o[2], s, 'pred', R2, pred_steps)
        # a jump of K increments inside the block against plain sweeps
        v = sum(x * 3 ** p for p, x in enumerate(dig2))
        Kmax = 3 ** D - 1 - v
        if Kmax >= 2 and it % 4 == 0:
            K = rnd.randint(1, min(Kmax, 30))
            if min(fast_runs(head + blk, L, D, K)[1:]) >= 3:
                dg, R3, s3, _ = fast_try(head + blk, L, D, K)
                stp, T = st, 0
                for _ in range(K):
                    stp, ss = C.sweep_sym(stp, True)[:2]
                    T += ss
                exp = [(WALL[dg[p]], R3[1 + p]) for p in reversed(range(D))]
                if stp[1][12:] != exp or stp[2] != R3[0] or T != s3:
                    bad += 1
                    print('JUMP MISMATCH', blk, L, K, stp[1][12:], stp[2], T, '|', exp, R3[0], s3)
    print('rule: %d mismatches in %d random blocks' % (bad, n))
    return bad == 0


# ---------------------------------------------------------------- driver
def plain(st, T, nsw):
    for _ in range(nsw):
        st, s = sweep(st)
        T += s
    return st, T


def test(start, total):
    if os.path.exists(str(start)):
        _, T, st = load(start)
    else:
        st, T = C.start_state(start)
    st0, T0 = st, T
    nj = 0
    e = Engine(st, T, 0)
    done = 0
    ok = True
    while done < total:
        st, T = e.st, e.T
        kind = e.step()
        nsw = e.n - done
        if kind in ('j', 'p', 'c', 'G', 'H', 'g'):
            ref, RT = plain(st, T, nsw)
            if ref != e.st or RT != e.T:
                print('MISMATCH', kind, nsw, C.DG.show(e.st)[:300], '|', C.DG.show(ref)[:300], e.T, RT)
                ok = False
                break
            nj += 1
        done = e.n
    print('%s: %d jumps/cycles checked against plain sweeps (%d sweeps from step %d), %s' % (
        'OK' if ok else 'FAIL', nj, done, T0, STATS))
    return ok


def load(path):
    """A state line `sweeps steps [r]W ... [last] END` as written by `run`."""
    import re
    w = open(path).read().split()
    toks = w[2:]
    digits = []
    for t in toks[:-2]:
        m = re.match(r'^\[(\d+)\](\w+)$', t)
        digits.append((m.group(2), int(m.group(1))))
    st = (False, digits, int(toks[-2][1:-1]), toks[-1])
    C.register(st)
    return int(w[0]), int(w[1]), st


def run(start, seconds, out, every=60):
    if os.path.exists(str(start)):
        n0, T, st = load(start)
    else:
        (st, T), n0 = C.start_state(start), 0
    e = Engine(st, T, n0)
    t0 = last = time.time()
    lastshape = None
    ev = open(os.environ['OEVENTS'], 'a') if os.environ.get('OEVENTS') else None
    while time.time() - t0 < seconds:
        kind = e.step()
        sh = (len(e.st[1]), tuple(w for w, r in e.st[1] if w not in WALL))
        if sh != lastshape:
            lastshape = sh
            if ev:
                ev.write('%d %d %s\n' % (e.n, e.T, C.DG.show(e.st)))
                ev.flush()
        if time.time() - last > every:
            last = time.time()
            print('AT %d sweeps, step %d (%.4e) %s %s' % (e.n, e.T, float(e.T), C.DG.show(e.st)[:500], STATS),
                  flush=True)
            with open(out, 'w') as f:
                f.write('%d %d %s\n' % (e.n, e.T, C.DG.show(e.st)))
    with open(out, 'w') as f:
        f.write('%d %d %s\n' % (e.n, e.T, C.DG.show(e.st)))
    print('END %d sweeps, step %d (%.4e) %s %s' % (e.n, e.T, float(e.T), C.DG.show(e.st), STATS), flush=True)


if __name__ == '__main__':
    a = sys.argv[2:]
    C.use('b2' if 'b2' in a else 'b1')
    a = [x for x in a if x not in ('b1', 'b2')]
    if sys.argv[1] == 'rule':
        sys.exit(0 if rule() else 1)
    if sys.argv[1] == 'test':
        sys.exit(0 if test(a[0], int(float(a[1]))) else 1)
    run(a[0], float(a[1]), a[2])
