"""An exact accelerator for the digit model (py/cdigits.py) of the draining ternary odometer pair
1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD (c2) and 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB (c1) (24 November 2026).

State: cdigits.py's sample, (ctx, digits, last, end), digits = [(wall, run)] from the far end (index 0) to the head.

Two ingredients, both exact:

1. The counter rule (checked against symbolic sweeps by `test`).  Let the bottom block be the longest run of digits
   at the head's end whose walls are Z, O, T (digits 0, 1, 2; the head's end is the least significant) and whose
   runs are all >= THR.  A sweep inside the block is one ternary increment: the trailing T digits (the chain, places
   0..q-1) become Z and the stop digit at place q goes up by one.  Then
       stop on O: the stop digit's run loses 1;   stop on Z: the run of place q-1 gains 1 (the last run if q = 0);
       the last run L always gains 1;
       steps = 10 * (sum of the chain's runs) + 28 q + 10 L + 42      (L and the runs before the sweep).
   So the 3^p - 1 increments that take places 0..p-1 from all Z to all T are an affine map, a translation of the
   runs plus a step count affine in them (`inner(p)`), and any number of increments short of a carry out of the
   block is a composition of O(places) such maps (`advance`).  A macro step jumps to just before the carry out.

2. Cycles.  Everything else is one symbolic sweep (caccel.sweep_sym, a run of the machine).  A shape is the state with
   every run >= THR replaced by `big` (and exact below).  When the sequence of shapes of the macro steps repeats
   twice with period P, every step of the period is the same rule (a translation of the big runs, steps affine in
   them), so the state at phase t of period m is the state at phase t of period 0 plus m times its change over one
   period.  M periods are then done at once, M as large as keeps every big run >= THR at every phase, with the step
   count summed as an arithmetic series.

    python3 py/oacc.py test START_STEPS SWEEPS [c1]     jumps and cycles against plain sweeps, states and steps
    python3 py/oacc.py run START|STATE.txt SECONDS OUT.txt [c1]
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import caccel as C  # noqa: E402

THR = int(os.environ.get('OTHR', 64))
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


def single(q, dq):
    """One increment with stop at place q (digit dq in {0, 1}), chain places 0..q-1.  Vector index 0 is L, 1 + p is
    the run of place p."""
    m = q + 2
    d = [0] * m
    b = [0] * m
    b[0] = 10
    for p in range(q):
        b[1 + p] = 10
    d[0] += 1
    if dq == 1:
        d[1 + q] -= 1
    elif q >= 1:
        d[q] += 1
    else:
        d[0] += 1
    return Tr(d, 28 * q + 42, b, 1)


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
    changes of `single` counted per place: place q loses one at each arrival that finds it at 1, place q - 1 (or
    L) gains one at each arrival that finds q at 0, L gains one per increment).  Same as _try's runs."""
    n = len(digits)
    dig = [VAL[digits[n - 1 - p][0]] for p in range(D)]
    R = [last + K] + [digits[n - 1 - p][1] for p in range(D)]
    u, pw = 0, 1
    for i in range(D):
        A = (u + K) // pw          # arrivals at place i
        R[1 + i] -= _cnt(0, A, dig[i], 1)
        z = _cnt(0, A, dig[i], 0)
        R[i] += z                  # place i - 1, or L for i = 0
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
    # sum of L before each increment: L0 + (t - 1) + #{s < t: (v0 + s) % 3 == 1}
    e0, ne = _prog(v0, K, 3, 1)
    sL = K * last + K * (K - 1) // 2 + ne * K - (ne * e0 + 3 * ne * (ne - 1) // 2)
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
            g0, ng = _prog(v0, K, 3 * m, m)          # stop at p + 1 on a Z: place p gains
            l0, nl = _prog(v0, K, m, 2 * mp)         # stop at p on an O: place p loses
            tot += after(g0, 3 * m, ng) - after(l0, m, nl)
            sR += tot
        mp = m
    steps = 42 * K + 28 * sq + 10 * sL + 10 * sR
    v = v0 + K
    dig2 = []
    for i in range(D):
        v, d = divmod(v, 3)
        dig2.append(d)
    return dig2, fast_runs(digits, last, D, K), steps, K


def runs_ok(digits, D, Kmax):
    """f(K) = (min(fast_runs(digits, ., D, K)[1:]) >= JTHR) for 0 <= K <= Kmax, evaluating only the places that can
    fall below JTHR by Kmax.  Place i loses one run per arrival that finds it at 1, so after K increments its run is
    at least r_i - (A_i(K) // 3 + 1), A_i(K) = (u_i + K) // 3^i its arrivals (gains only raise it); a place whose
    bound at Kmax is >= JTHR is >= JTHR for every K <= Kmax and is left out.  The others are evaluated exactly as in
    fast_runs (own losses, gains from the place above)."""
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
    cand = [i for i in range(D) if r[i] - ((us[i] + Kmax) // pws[i] // 3 + 1) < JTHR]

    def f(K):
        for i in range(len(cand)):
            i = cand[i]
            R = r[i] - _cnt(0, (us[i] + K) // pws[i], dig[i], 1)
            if i + 1 < D:
                R += _cnt(0, (us[i + 1] + K) // pws[i + 1], dig[i + 1], 0)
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
    if last < JTHR:
        return None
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


SPLICE = int(os.environ.get('OSPLICE', 6))   # chains of at least this many T digits are spliced (0: never)
STATS['spliced'] = 0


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


def macro(st):
    """(state, steps, sweeps, kind)"""
    j = jump(st)
    if j:
        return j
    s2, s = sweep(st)
    return s2, s, 1, 's'


# ---------------------------------------------------------------- 2. cycles
def shape(st):
    ctx, digits, last, end = st
    return (ctx, end, tuple((w, r if r < THR else -1) for w, r in digits), last if last < THR else -1)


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
        if self.hist and self.hist[-1][4] == 'p':
            h = ('p', len(self.hist))          # no cycle runs through a partial jump
        self.hist.append([h, st, self.T, self.n, None])
        k = len(self.hist) - 1
        prev = self.seen.get(h)
        self.seen[h] = k
        if prev is not None and self.try_cycle(prev, k):
            return 'c'
        if len(self.hist) > 2 * PMAX + 2:
            self.reset()
        s2, s, nsw, kind = macro(st)
        self.hist[-1][4] = kind
        self.st, self.T, self.n = s2, self.T + s, self.n + nsw
        if kind in 'jp':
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


# ---------------------------------------------------------------- driver
def plain(st, T, nsw):
    for _ in range(nsw):
        st, s = sweep(st)
        T += s
    return st, T


def test(start, total):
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
        if kind in ('j', 'p', 'c'):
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
    C.use(([x for x in a if x in ('c1', 'c3', 'c4')] + ['c2'])[0])
    a = [x for x in a if x not in ('c1', 'c2', 'c3', 'c4')]
    if sys.argv[1] == 'test':
        sys.exit(0 if test(a[0], int(float(a[1]))) else 1)
    run(a[0], float(a[1]), a[2])
