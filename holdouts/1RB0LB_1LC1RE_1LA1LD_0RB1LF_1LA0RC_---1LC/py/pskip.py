"""Period-skip driver around the exact region-memo accelerator (tools/py/bbtools/regaccel.py).

At every *arrival* (top level: the head at the right end facing blank tape) the run-length tape s.L is recorded as
a shape (block symbols, small counts exact, big counts 'B') and a count vector.  When the shapes of the last 2P
arrivals repeat with period P and, at the current arrival and the two P before it, every big count c satisfies one
affine law  c(n+P) = a*c(n) + b  (a = 1: translation, a >= 2: growth), the run jumps K periods at once: each count
becomes a^K c + b (a^K - 1)/(a - 1).  K is chosen so that every shrinking count keeps a margin of MARGIN periods'
decrement (the run-out itself is then computed exactly by regaccel) and the growing counts stay below CAP bits.

Trust: the jump is an extrapolation of an observed law (heuristic), every arrival in between is exact regaccel.
Steps: regaccel's step count is exact between jumps; a jump adds a lower bound K * (steps of the last period),
valid when the period's step count does not decrease (it grows with the counts), so the reported step count is a
lower bound once any jump was made (flag 'lb').

Counts larger than CAP bits are replaced (option `res`) by values known only by residues and size (res.py: H2 level
towers); the jump K can then itself be such a value (tower level), with a^K computed from K's residues.

usage: python3 pskip.py MACHINE K SECONDS [mirror] [res] [cap=BITS] [margin=PERIODS] [log=SEC] [ckpt=FILE] [noskip]
                        [arrivals=N] [maxK2=E] [vj]
  e.g. python3 pskip.py 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB 6 1380 cap=20000 res log=30 maxK2=10000000 vj
       python3 pskip.py 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC 6 600 mirror cap=20000 res log=60 maxK2=10000000 vj
Checks: pval.py (skip-run against plain regaccel), pval2.py (residue run against exact skip-run), pval3.py (tower-level
jump residues against exact arithmetic).
"""
import math
import os
import pickle
import sys
import threading
import time

_HERE = os.path.dirname(os.path.abspath(__file__))
_ROOT = os.path.abspath(os.path.join(_HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(_ROOT, 'tools', 'py', 'bbtools'))
sys.path.insert(0, _HERE)
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
import regaccel as RA  # noqa: E402

BIGT = 64
HUGE = 20000   # bits: step polynomials with inputs this large are dropped (steps become a lower bound)
from recaccel import Poly as _Poly  # noqa: E402
from fractions import Fraction as _Fr  # noqa: E402
DROPPED = [0]


from res import Res, Undecided, default_modulus, Atom, _mk  # noqa: E402


def _factor_small(M):
    f = {}
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        while M % q == 0:
            f[q] = f.get(q, 0) + 1
            M //= q
    if M != 1:
        raise Undecided('modulus has a large prime factor')
    return f


def pow_res(a, K, M):
    """(a^K mod M', M') for the largest M' | M for which this is determined; K an int or a Res."""
    if not isinstance(K, Res):
        return pow(a, K, M), M
    f = _factor_small(M)
    parts = []
    for q, e in f.items():
        if a % q == 0:
            parts.append((q ** e, 0))              # K is huge, so a^K = 0 mod q^e
            continue
        # largest e' <= e with lambda(q^e') | K.M
        KM = K.M
        res = None
        for ee in range(e, 0, -1):
            lam = (2 ** max(ee - 2, 0) if ee >= 3 else (1 if ee == 1 else 2)) if q == 2 else q ** (ee - 1) * (q - 1)
            if KM % lam == 0:
                res = (q ** ee, pow(a, K % lam + lam, q ** ee))
                break
        if res is not None:
            parts.append(res)
    Mp = 1
    x = 0
    for m, r in parts:
        # CRT
        if Mp == 1:
            x, Mp = r % m, m
        else:
            inv = pow(Mp, -1, m)
            x = x + Mp * (((r - x) * inv) % m)
            Mp *= m
            x %= Mp
    return x, Mp
RESMOD = default_modulus()


def _huge(x):
    if isinstance(x, Res):
        return True
    try:
        if isinstance(x, _Fr):
            return x.numerator.bit_length() > HUGE
        return isinstance(x, int) and x.bit_length() > HUGE
    except AttributeError:
        return False


_ev0, _subst0, _soi0 = _Poly.ev, _Poly.subst, RA.sum_over_i


def _ev(self, xs):
    if any(_huge(x) for x in xs) or any(_huge(c) for c in self.t.values()):
        DROPPED[0] += 1
        return _Fr(0)
    return _ev0(self, xs)


def _subst(self, env):
    if any(_huge(c) for p in env.values() for c in p.t.values()):
        DROPPED[0] += 1
        return _Poly()
    return _subst0(self, env)


def _soi(p, n):
    if any(_huge(c) for c in p.t.values()) or any(_huge(c) for c in n.t.values()):
        DROPPED[0] += 1
        return _Poly()
    return _soi0(p, n)


_Poly.ev, _Poly.subst, RA.sum_over_i = _ev, _subst, _soi


def shape_counts(L):
    sh, cs = [], []
    for s, c in L:
        if c == RA.INF:
            sh.append((s, 'I'))
        elif c < BIGT:
            sh.append((s, c))
        else:
            sh.append((s, 'B'))
            cs.append(c)
    return tuple(sh), cs


def fit_res(c0, c1, c2, cached=None):
    cands = ([cached[0]] if cached else []) + list(range(1, 17))
    for a in cands:
        try:
            d1 = c1 - a * c0
            d2 = c2 - a * c1
        except Undecided:
            continue
        if type(d1) is int and type(d2) is int and d1 == d2:
            return (a, d1)
    return None


def fit(c0, c1, c2, cached=None):
    """a, b with c1 = a c0 + b and c2 = a c1 + b, a >= 1 integer, or None"""
    if isinstance(c0, Res) or isinstance(c1, Res) or isinstance(c2, Res):
        return fit_res(c0, c1, c2, cached)
    if c1 - c0 == c2 - c1:
        return (1, c1 - c0)
    if c1 == c0:
        return None
    num = c2 - c1
    den = c1 - c0
    if num % den:
        return None
    a = num // den
    if a < 2:
        return None
    b = c1 - a * c0
    if c2 != a * c1 + b:
        return None
    return (a, b)


def ilog2(x):
    return x.bit_length()


class Runner:
    def __init__(self, m, k, cap_bits=4_000_000, margin=4, log_every=1, noskip=False):
        self.s = RA.Sim(m, k)
        self.k = k
        self.cap = cap_bits
        self.margin = margin
        self.noskip = noskip
        self.hist = []          # (shape, counts, steps) of recent arrivals
        self.arr = 0            # arrival index (counts jumped periods)
        self.lb = False         # steps are a lower bound
        self.jumps = 0
        self.jumped_arrivals = 0
        self.log_every = log_every
        self.events = []
        self.lawcache = {}
        self.maxK = 10 ** 30
        self.verbose_jumps = False
        self.resmode = False
        self.maxlg = 0
        self.stopreason = None

    def try_skip(self):
        H = self.hist
        n = len(H) - 1
        for P in range(1, 80):
            if n - 2 * P < 0:
                break
            if any(H[n - j][0] != H[n - j - P][0] for j in range(P + 1)):
                continue
            if H[n - 2 * P][0] != H[n][0]:
                continue
            c0, c1, c2 = H[n - 2 * P][1], H[n - P][1], H[n][1]
            laws = []
            ok = True
            cache = self.lawcache.get((P, H[n][0]))
            for i, (x0, x1, x2) in enumerate(zip(c0, c1, c2)):
                f = fit(x0, x1, x2, cache[i] if cache else None)
                if f is None:
                    ok = False
                    break
                laws.append(f)
            if not ok:
                continue
            self.lawcache[(P, H[n][0])] = laws
            # choose K: the shrinking count with the shortest lifetime binds the jump
            shr = [(i, x, -b) for i, ((a, b), x) in enumerate(zip(laws, c2)) if a == 1 and b < 0]
            self.bind = None
            if not shr:
                self.stopreason = 'no shrinking count bounds the jump'
                raise Undecided(self.stopreason)

            def life_lg(x, d):
                return (x.lg if isinstance(x, Res) else x.bit_length() - 1) - (d.bit_length() - 1)
            best = None
            for i, x, d in shr:
                if best is None:
                    best = (i, x, d)
                    continue
                bi, bx, bd = best
                if not isinstance(x, Res) and not isinstance(bx, Res):
                    if x // d < bx // bd:
                        best = (i, x, d)
                    continue
                l1, l2 = life_lg(x, d), life_lg(bx, bd)
                if l1 <= l2 - 3:
                    best = (i, x, d)
                elif l2 <= l1 - 3:
                    pass
                else:
                    self.stopreason = 'two shrinking counts with lifetimes of similar size'
                    raise Undecided(self.stopreason)
            bi, bx, bd = best
            self.bind = (bi, bx.bit_length(), -bd)
            if not isinstance(bx, Res):
                K = (bx - self.margin * bd - BIGT) // bd
                subst = None
            else:
                # tower level: K is huge.  K = (x - off) // bd computed by splitting x's atoms, so that K stays
                # linked to x and x - bd*K comes out exact
                off = self.margin * bd + BIGT
                K = (bx - off) // bd
                subst = (bi, bx - bd * K)
                if type(subst[1]) is not int:
                    raise Undecided('binding count not exact after the jump')
            grow = [x for (a, b), x in zip(laws, c2) if a >= 2 and not isinstance(x, Res)]
            if grow and not self.resmode:
                amax = max(a for a, b in laws)
                biggest = max(x.bit_length() for x in grow)
                room = self.cap - biggest
                if room <= 0:
                    return False
                kk = int(room / max(1.0, __import__('math').log2(amax)))
                K = min(K, kk)
            if not isinstance(K, Res):
                K = min(K, self.maxK)
                if K < 3:
                    continue
            # apply
            st_period = H[n][2] - H[n - P][2]
            idx = 0
            for e in self.s.L:
                c = e[1]
                if c != RA.INF and c >= BIGT:
                    a, b = laws[idx]
                    if a == 1:
                        e[1] = c + K * b
                    else:
                        if self.resmode and not isinstance(c, Res) and (isinstance(K, Res) or c.bit_length() + (K * int(math.log2(a) * 1000)) // 1000 > self.cap):
                            c = Res.of(c, RESMOD)
                        if isinstance(c, Res):
                            if c.sign() < 0:
                                raise Undecided('negative growing count')
                            M0 = c.M
                            xg, Mr = pow_res(a, K, M0 * (a - 1))
                            if Mr % (a - 1) or (xg - 1) % (a - 1):
                                raise Undecided('geometric sum not determined')
                            geo = (xg - 1) // (a - 1)
                            aK2, Mr2 = pow_res(a, K, M0)
                            Mf = math.gcd(Mr // (a - 1), Mr2)
                            num = int(math.log2(a) * 10 ** 6)
                            lg = c.lg + (K * num) // 10 ** 6
                            e[1] = Res.atom(aK2 * c.r + b * geo, Mf, lg)
                            self.maxlg = max(self.maxlg, lg)
                        else:
                            aK = pow(a, K)
                            e[1] = aK * c + b * (aK - 1) // (a - 1)
                    if subst is not None and idx == subst[0]:
                        e[1] = subst[1]
                    idx += 1
            if not isinstance(st_period, Res) and not isinstance(K, Res):
                self.s.steps += K * st_period
            self.lb = True
            self.arr += K * P
            self.jumps += 1
            self.jumped_arrivals += K * P
            self.events.append((self.arr, P, K, [l for l in laws]))
            if self.verbose_jumps:
                print('J bind %s arr~2^%s P %d K~2^%s laws %s | %s' % (self.bind, self.arr.bit_length(), P, K.bit_length(),
                      ' '.join('%d:%s' % (a, ('2^%d' % b.bit_length()) if abs(b) > 10 ** 6 else b) for a, b in laws),
                      ' '.join(fmtc(c) for x, c in self.s.L[1:])[-1500:]), flush=True)
            self.hist = []
            return True
        return False

    def arrival(self):
        s = self.s
        sh, cs = shape_counts(s.L)
        for c in cs:
            if isinstance(c, Res):
                self.maxlg = max(self.maxlg, c.lg)
            elif c.bit_length() > self.maxlg:
                self.maxlg = c.bit_length() - 1
        self.hist.append((sh, cs, s.steps))
        if len(self.hist) > 170:
            del self.hist[:10]
        self.arr += 1
        if not self.noskip:
            self.try_skip()

    def run(self, seconds, max_arr=None, logf=None, cb=None):
        s = self.s
        t0 = time.time()
        s.deadline = t0 + seconds + 10 ** 6
        sys.setrecursionlimit(1000000)
        lastlog = 0
        try:
            while time.time() - t0 < seconds and (max_arr is None or self.arr < max_arr):
                if len(s.R) == 1 and s.d == 1:
                    self.arrival()
                    if cb:
                        cb(self)
                    if logf and (time.time() - lastlog > self.log_every):
                        lastlog = time.time()
                        logf(self)
                    if max_arr is not None and self.arr >= max_arr:
                        break
                    s.q, s.d = s.basic(s.L, s.R, 1, s.q, s.d, None)
                    continue
                s.q = s.E(s.L, s.R, 1, s.q, s.d, None)
                s.d = 1
        except (RA.Halt, RA.NonHalt, RA.Budget) as e:
            print('EXC', type(e).__name__, s.halted, s.nonhalt, flush=True)
        except Undecided as e:
            import traceback
            traceback.print_exc()
            print('UNDECIDED', e, flush=True)
            self.stopreason = 'undecided: %s' % e


def fmtc(c):
    if isinstance(c, Res):
        try:
            return 'R2^%s[%d]' % (c.lg, c.r % 2 ** 12)
        except Undecided:
            return repr(c)
    if c == RA.INF:
        return 'inf'
    if c < 10 ** 12:
        return str(c)
    return '2^%d' % c.bit_length()


def summary(r):
    s = r.s
    sb = max(s.steps.bit_length(), r.maxlg + 2)
    try:
        sd = sb * 30103 // 100000
    except Undecided:
        sd = '?'
    return 'drop %d arr~2^%s jumps %d steps%s ~2^%s (10^%s) nL %d | %s' % (
        DROPPED[0], r.arr.bit_length(), r.jumps, '>=' if r.lb else '=', sb, sd,
        len(s.L), ' '.join('%s^%s' % (format(x, '0%db' % r.k), fmtc(c)) for x, c in s.L[1:])[-900:])


if __name__ == '__main__':
    m, k, sec = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    opts = dict(a.split('=', 1) for a in sys.argv[4:] if '=' in a)
    if 'mirror' in sys.argv[4:]:
        m = RA.mirror(m)
    cap = int(float(opts.get('cap', 4e6)))
    margin = int(opts.get('margin', 4))
    ck = opts.get('ckpt')
    out = {}

    def go():
        if ck and os.path.exists(ck):
            r = pickle.load(open(ck, 'rb'))
            for key, v in list(r.s.memo.items()):
                if type(v) is object:
                    r.s.memo[key] = RA.FAIL
            r.hist = []
            print('resumed', flush=True)
        else:
            r = Runner(m, k, cap, margin, float(opts.get('log', 30)), 'noskip' in sys.argv[4:])
            r.resmode = 'res' in sys.argv[4:]
            r.maxK = 2 ** int(opts['maxK2']) if 'maxK2' in opts else int(float(opts.get('maxK', 1e30)))
            r.verbose_jumps = 'vj' in sys.argv[4:]
        lastck = [time.time()]

        def logf(rr):
            print(time.strftime('%H:%M:%S'), summary(rr), flush=True)
            if ck and time.time() - lastck[0] > 300:
                h = rr.hist
                rr.hist = []
                pickle.dump(rr, open(ck + '.tmp', 'wb'))
                os.replace(ck + '.tmp', ck)
                rr.hist = h
                lastck[0] = time.time()
        r.run(sec, int(float(opts['arrivals'])) if 'arrivals' in opts else None, logf=logf)
        print('END', summary(r), flush=True)
        print('halted', r.s.halted, 'events', len(r.events), flush=True)
        for e in r.events[-30:]:
            print('JUMP at arr', e[0], 'P', e[1], 'K', e[2], 'laws', [(a, b) for a, b in e[3]][:40], flush=True)
        out['r'] = r
        if ck:
            r.hist = []
            pickle.dump(r, open(ck + '.tmp', 'wb'))
            os.replace(ck + '.tmp', ck)
    threading.stack_size(1024 * 1024 * 1024)
    th = threading.Thread(target=go)
    th.start()
    th.join()
