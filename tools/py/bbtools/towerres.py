"""Numbers too large to write down, known by their residues: the arithmetic of level towers.

Some machines run in *levels*: a counter of value T at one level makes the next level's counter about b^T, or
(b^(c + d T) - e) / m, and the kind of the next level is chosen by a remainder (T mod 3, mod 4, ...).  After two or
three levels the numbers have more digits than any computer can hold, but every question the level map asks is a
remainder, and remainders of b^T need only remainders of T (Euler/Carmichael).  Three of the decided BB(6) machines
were settled this way (busycoq PRs 64, 66 and 75: 25, 14 and many levels).

`TNum` is a natural number known either exactly (a Python int) or by

  * its residue modulo M = prod p^e over a fixed set of primes, with a precision e_p for each prime, and
  * a lower bound on its size (`lo`: the number is at least `lo` if `lo_lvl` is 0, at least 2^lo if it is 1,
    at least 2^(2^lo) if it is 2).

The operations keep both honest: a residue is only ever reported modulo what is really known, and a comparison
is only answered when the lower bound decides it; otherwise `Unknown` is raised.  Division by d consumes
precision (x mod d·M gives (x // d) mod M); a power b^x needs x modulo lambda(p^e) (Carmichael), which for the
primes {2, 3} is again a product of powers of 2 and 3: so a modulus 2^A 3^B carries through any number of levels,
losing a few digits of precision per division and per exponent.

`levels(step, x0, n, prec)` runs a level map written with these operations; when a level asks for a remainder
that is not known any more it raises `NeedPrecision`, and the driver restarts from x0 with more precision.

usage:
  python3 -m bbtools.towerres test [N]       N random expressions checked against exact integers (default 3000)
  python3 -m bbtools.towerres demo [LEVELS]   a level map of the PR 66 kind run for LEVELS levels (default 14)
"""
import math
import random
import sys


class Unknown(Exception):
    """A comparison that the known lower bound does not decide."""


class NeedPrecision(Exception):
    """A residue was asked modulo more than is known."""


def factor(n, primes):
    """{p: e} for n over `primes`, and the cofactor."""
    f = {}
    for p in primes:
        while n % p == 0:
            n //= p
            f[p] = f.get(p, 0) + 1
    return f, n


def carmichael_pp(p, e):
    """lambda(p^e)."""
    if e == 0:
        return 1
    if p == 2:
        return 1 if e == 1 else 2 if e == 2 else 2 ** (e - 2)
    return (p - 1) * p ** (e - 1)


def modulus(prec):
    m = 1
    for p, e in prec.items():
        m *= p ** e
    return m


def crt(parts):
    """parts: list of (residue, modulus) with coprime moduli -> (residue, modulus)."""
    r, m = 0, 1
    for ri, mi in parts:
        if mi == 1:
            continue
        # solve x = r mod m, x = ri mod mi
        t = ((ri - r) * pow(m, -1, mi)) % mi
        r, m = r + m * t, m * mi
    return r % m, m


class TNum:
    """A natural number: exact, or a residue with precision plus a lower bound on its size."""

    __slots__ = ("exact", "res", "prec", "lo", "lvl")
    PRIMES = (2, 3)
    BIG = 1 << 4096          # exact ints above this are converted to residues (keeps the arithmetic cheap)
    PREC = {2: 256, 3: 256}  # the precision such a conversion keeps (the level driver sets it)

    def __init__(self, exact=None, res=None, prec=None, lo=0, lvl=0):
        self.exact, self.res, self.prec, self.lo, self.lvl = exact, res, prec, lo, lvl

    # ---- construction -------------------------------------------------------------------------------------------
    @classmethod
    def of(cls, n, prec=None):
        """An exact number; with `prec` given and n huge, its residue instead."""
        if n < 0:
            raise ValueError("TNum is a natural number")
        t = cls(exact=n)
        if prec is not None and n > cls.BIG:
            t = t.forget(prec)
        return t

    def forget(self, prec):
        """The same number known only modulo prod p^prec[p] (and by its size)."""
        if self.exact is None:
            p2 = {p: min(prec.get(p, 0), self.prec.get(p, 0)) for p in set(prec) | set(self.prec)}
            return TNum(None, self.res % modulus(p2), p2, self.lo, self.lvl)
        n = self.exact
        lo, lvl = (n, 0) if n < (1 << 64) else (n.bit_length() - 1, 1)
        return TNum(None, n % modulus(prec), dict(prec), lo, lvl)

    def is_exact(self):
        return self.exact is not None

    def _p(self):
        """Precision dict (an exact number is known modulo anything: None)."""
        return None if self.exact is not None else self.prec

    # ---- size -----------------------------------------------------------------------------------------------------
    def log2_lo(self):
        """A lower bound on log2(self) (inf if beyond floats, -inf for 0), and its level."""
        if self.exact is not None:
            return (math.log2(self.exact) if self.exact > 0 else -math.inf), 1
        if self.lvl == 0:
            return (math.log2(self.lo) if self.lo > 0 else -math.inf), 1
        return float(self.lo), self.lvl

    def ge(self, c):
        """self >= c for an exact int c; raises Unknown if the bound does not decide."""
        if self.exact is not None:
            return self.exact >= c
        if c <= 0:
            return True
        if self.lvl == 0:
            if self.lo >= c:
                return True
        elif self.lvl == 1:
            if self.lo >= c.bit_length():
                return True
        else:
            if self.lo >= 64 or 2 ** self.lo >= c.bit_length():
                return True
        raise Unknown("cannot tell whether a residue-only number is >= %d" % c)

    def gt(self, c):
        return self.ge(c + 1)

    def lt(self, c):
        return not self.ge(c)

    # ---- residues -------------------------------------------------------------------------------------------------
    def mod(self, m):
        """self mod m, if it is known; else NeedPrecision."""
        if self.exact is not None:
            return self.exact % m
        f, rest = factor(m, self.PRIMES)
        if rest != 1 or any(self.prec.get(p, 0) < e for p, e in f.items()):
            raise NeedPrecision("residue mod %d asked, known mod %s" % (m, self.prec))
        return self.res % m

    def known_mod(self):
        return None if self.exact is not None else modulus(self.prec)

    # ---- arithmetic -----------------------------------------------------------------------------------------------
    @staticmethod
    def _wrap(x):
        return x if isinstance(x, TNum) else TNum.of(x)

    @staticmethod
    def _meet(a, b):
        if a is None:
            return dict(b)
        if b is None:
            return dict(a)
        return {p: min(a.get(p, 0), b.get(p, 0)) for p in set(a) | set(b)}

    def _norm(self):
        if self.exact is not None and self.exact > self.BIG:
            return self.forget(self.PREC)
        return self

    def __add__(self, other):
        o = self._wrap(other)
        if self.exact is not None and o.exact is not None:
            return TNum(self.exact + o.exact)._norm()
        prec = self._meet(self._p(), o._p())
        m = modulus(prec)
        res = (self.mod(m) if self.exact is None else self.exact % m) + (o.res if o.exact is None else o.exact)
        big = self if self.exact is None else o
        return TNum(None, res % m, prec, big.lo, big.lvl)

    __radd__ = __add__

    def sub(self, c):
        """self - c for an exact natural c; the result must be >= 0 (checked by the size bound)."""
        if self.exact is not None:
            if self.exact < c:
                raise ValueError("negative")
            return TNum(self.exact - c)
        if not self.ge(c):
            raise ValueError("negative")
        m = modulus(self.prec)
        lo, lvl = self.lo, self.lvl
        if lvl == 0:
            lo -= c
        elif lvl == 1:
            lo = lo - 1 if lo - 1 >= c.bit_length() else 0     # x - c >= x / 2 when x >= 2c
            lvl = 1 if lo else 0
        return TNum(None, (self.res - c) % m, dict(self.prec), lo, lvl)

    def __mul__(self, other):
        o = self._wrap(other)
        if self.exact is not None and o.exact is not None:
            return TNum(self.exact * o.exact)._norm()
        if (self.exact == 0) or (o.exact == 0):
            return TNum(0)
        prec = self._meet(self._p(), o._p())
        m = modulus(prec)
        ra = self.exact if self.exact is not None else self.res
        rb = o.exact if o.exact is not None else o.res
        la, va = self.log2_lo()
        lb, vb = o.log2_lo()
        if va == 1 and vb == 1:
            lo, lvl = la + lb, 1
        else:                                   # the larger one dominates
            lo, lvl = (la, va) if (va, la) >= (vb, lb) else (lb, vb)
        lo, lvl = _clean(lo, lvl)
        return TNum(None, (ra * rb) % m, prec, lo, lvl)

    __rmul__ = __mul__

    def floordiv(self, d):
        """self // d for an exact d >= 1 whose primes are among PRIMES (consumes precision)."""
        if self.exact is not None:
            return TNum(self.exact // d)
        f, rest = factor(d, self.PRIMES)
        if rest != 1:
            raise NeedPrecision("division by %d: only primes %s are tracked" % (d, self.PRIMES))
        r = self.mod(d)
        prec = {p: self.prec.get(p, 0) - f.get(p, 0) for p in self.prec}
        if any(v < 0 for v in prec.values()):
            raise NeedPrecision("division by %d below the known precision %s" % (d, self.prec))
        m = modulus(prec)
        q = ((self.res - r) // d) % m        # (x - r)/d mod M/d from x mod M
        lo, lvl = self.lo, self.lvl
        if lvl == 0:
            lo //= d
        elif lvl == 1:
            lo = lo - math.log2(d) - 1
        lo, lvl = _clean(lo, lvl)
        return TNum(None, q, prec, lo, lvl)

    def __floordiv__(self, d):
        return self.floordiv(d)

    def divexact(self, d):
        """self / d, checking that d divides self (as far as the residues show)."""
        if self.mod(d) != 0:
            raise ValueError("%d does not divide" % d)
        return self.floordiv(d)

    def powof(self, b, prec_target=None):
        """b ** self for an exact base b >= 2.  The result is known modulo every p^e of `prec_target`
        (default: the primes of TNum at the precision self allows) that self's residue supports."""
        if self.exact is not None and (self.exact.bit_length() <= 20 or self.exact * math.log2(b) < 4096):
            return TNum(b ** self.exact)._norm()
        e = self
        if prec_target:
            target = prec_target
        elif e.exact is not None:
            target = dict(self.PREC)
        else:                                    # nothing beyond what the exponent's residue can support
            top = max(e.prec.values()) + 2
            target = {p: top for p in self.PRIMES}
        parts, prec = [], {}
        fb, _ = factor(b, self.PRIMES)
        for p, want in target.items():
            vp = fb.get(p, 0)
            # largest k <= want for which b^e mod p^k is determined
            best = 0
            if vp > 0:
                # b^e divisible by p^(vp*e); e is large, so mod p^k it is 0 once vp*e >= k
                k = want
                try:
                    zero = e.ge(-(-k // vp))
                except Unknown:
                    zero = False
                if zero:
                    parts.append((0, p ** k))
                    prec[p] = k
                    continue
            lo_k, hi_k = 0, want
            while lo_k < hi_k:                   # binary search for the largest k whose lambda e supports
                mid = (lo_k + hi_k + 1) // 2
                if _exp_known(e, carmichael_pp(p, mid)):
                    lo_k = mid
                else:
                    hi_k = mid - 1
            best = lo_k
            if vp > 0:
                best = 0                         # a non-unit base with a small exponent: leave it out
            if best:
                lam = carmichael_pp(p, best)
                ee = e.mod(lam)
                # e >= best is guaranteed (e is huge), so e mod lam with lam | ... gives b^e = b^(ee) * b^lam*... mod p^k
                # for a unit b, b^lam = 1 mod p^k
                parts.append((pow(b, ee, p ** best), p ** best))
            prec[p] = best
        r, m = crt(parts)
        la, va = e.log2_lo()
        lo = la + math.log2(math.log2(b)) if va == 1 else la
        lvl = va + 1
        lo, lvl = _clean(lo, lvl)
        return TNum(None, r % m if m > 1 else 0, prec, lo, lvl)

    def __repr__(self):
        if self.exact is not None:
            s = str(self.exact)
            return s if len(s) < 40 else "%s...(%d digits)" % (s[:12], len(s))
        size = {0: ">=%s" % self.lo, 1: ">=2^%.4g" % self.lo, 2: ">=2^2^%.4g" % self.lo}.get(
            self.lvl, ">=tower%d(%.4g)" % (self.lvl, self.lo))
        return "TNum(%s, mod %s)" % (size, "*".join("%d^%d" % (p, e) for p, e in sorted(self.prec.items()) if e))


def _clean(lo, lvl):
    """Normalise a size bound: move to the next level when the float gets large."""
    if lvl == 1 and lo > 1e300:
        return math.log2(lo), 2
    if lvl >= 1 and lo < 0:
        return 0, 0
    return lo, lvl


def _exp_known(e, lam):
    """Is e mod lam known?"""
    try:
        e.mod(lam)
        return True
    except NeedPrecision:
        return False


# ---- the level driver ---------------------------------------------------------------------------------------------

def levels(step, x0, n, prec=None, grow=2, max_prec=1 << 14, log=None):
    """Iterate `step(level, state) -> state or ('stop', info)` n times from x0 (a tuple of ints/TNums or one TNum).
    States become residue-only as soon as they pass TNum.BIG.  On NeedPrecision, restart with `grow` times the
    precision.  Returns (states, prec) where states[i] is the state after i levels (or the stop marker)."""
    prec = dict(prec or {p: 32 for p in TNum.PRIMES})
    while True:
        try:
            TNum.PREC = dict(prec)
            states, x = [x0], _lift(x0, prec)
            for i in range(n):
                x = step(i, x)
                if isinstance(x, tuple) and x and x[0] == 'stop':
                    states.append(x)
                    break
                x = _lift(x, prec)
                states.append(x)
                if log:
                    log(i, x)
            return states, prec
        except NeedPrecision as ex:
            if max(prec.values()) * grow > max_prec:
                raise
            prec = {p: e * grow for p, e in prec.items()}
            if log:
                log(-1, "more precision: %s (%s)" % (prec, ex))


def _lift(x, prec):
    if isinstance(x, tuple):
        return tuple(_lift(v, prec) for v in x)
    if isinstance(x, int):
        x = TNum.of(x)
    if x.exact is not None and x.exact > TNum.BIG:
        return x.forget(prec)
    return x


# ---- self-test ----------------------------------------------------------------------------------------------------

def _rand_expr(rng, depth):
    """A random expression tree over small numbers: ('n', k) | ('+', a, b) | ('*', a, b) | ('-', a, c) |
    ('//', a, d) | ('^', b, a)."""
    if depth == 0 or rng.random() < 0.2:
        return ('n', rng.randint(0, 50))
    op = rng.choice(['+', '*', '-', '//', '^', '^'])
    if op == '^':
        return ('^', rng.choice([2, 3, 4, 6, 8, 9, 5, 7]), _rand_expr(rng, depth - 1))
    if op == '//':
        return ('//', _rand_expr(rng, depth - 1), rng.choice([2, 3, 4, 6, 9, 8, 12, 27]))
    if op == '-':
        return ('-', _rand_expr(rng, depth - 1), rng.randint(0, 5))
    return (op, _rand_expr(rng, depth - 1), _rand_expr(rng, depth - 1))


def _eval(e, mode, prec):
    k = e[0]
    if k == 'n':
        return e[1] if mode == 'int' else TNum.of(e[1])
    if k == '^':
        a = _eval(e[2], mode, prec)
        if mode == 'int':
            if a > 2000:
                raise OverflowError
            return e[1] ** a
        if a.exact is not None and a.exact > 60:
            a = a.forget(prec)                     # force the residue path even for moderate sizes
        return a.powof(e[1], prec)
    if k == '//':
        a = _eval(e[1], mode, prec)
        return a // e[2] if mode == 'int' else a.floordiv(e[2])
    if k == '-':
        a = _eval(e[1], mode, prec)
        if mode == 'int':
            if a < e[2]:
                raise ValueError
            return a - e[2]
        return a.sub(e[2])
    a, b = _eval(e[1], mode, prec), _eval(e[2], mode, prec)
    if mode == 'int':
        if (a.bit_length() + b.bit_length()) > 200000:
            raise OverflowError
        return a + b if k == '+' else a * b
    return a + b if k == '+' else a * b


def selftest(n=3000, seed=1):
    rng = random.Random(seed)
    prec = {2: 40, 3: 30}
    checked = unknown = 0
    for _ in range(n):
        e = _rand_expr(rng, rng.randint(1, 5))
        try:
            v = _eval(e, 'int', prec)
        except (OverflowError, ValueError):
            continue
        try:
            t = _eval(e, 't', prec)
        except (Unknown, NeedPrecision, ValueError):
            unknown += 1
            continue
        if t.exact is not None:
            assert t.exact == v, (e, t, v)
        else:
            m = modulus(t.prec)
            assert t.res % m == v % m, (e, t, v % m)
            # the size bound must be a lower bound
            lg, lvl = t.log2_lo()
            if v > 0 and lvl == 1 and lg != -math.inf:
                assert lg <= math.log2(v) + 1e-9, (e, t, v.bit_length())
        checked += 1
    # exponent towers checked against pow() with exact exponents
    towers = 0
    for _ in range(300):
        b1, b2 = rng.choice([2, 3, 5, 7, 4]), rng.choice([2, 3, 5, 7, 6])
        x = rng.randint(10, 300)
        inner = b2 ** x                            # exact, moderate
        M = 2 ** 30 * 3 ** 20
        want = pow(b1, inner, M)
        t = TNum.of(x).forget({2: 60, 3: 40}).powof(b2, {2: 60, 3: 40}).powof(b1, {2: 30, 3: 20})
        mm = modulus(t.prec)
        if mm > 1:
            assert t.res % mm == want % mm, (b1, b2, x)
            towers += 1
    print("towerres: %d random expressions agree with exact integers (%d undecided), %d exponent towers agree"
          % (checked, unknown, towers))


def demo(n=14):
    """A level map of the kind of busycoq PR 66 (not that machine's exact constants): a counter word of value T
    counts to 4^(2 + 2T); the next value is (that - r)/3 with the class r chosen by the remainder mod 3, and the
    map 'stops' (would halt) when the new value is 2 mod 9."""
    def step(i, T):
        big = (T * 2 + 2).powof(4) if not T.is_exact() or T.exact > 1000 else TNum.of(4 ** (2 + 2 * T.exact))
        r = big.mod(3)
        nxt = big.sub(r).floordiv(3) + (T.mod(3) + 1)
        if nxt.mod(9) == 2:
            return ('stop', i, nxt)
        return nxt

    def log(i, x):
        if i >= 0:
            print("level %2d: %r   mod 9 = %s" % (i + 1, x, x.mod(9) if not isinstance(x, tuple) else ''))
        else:
            print("  " + x)
    states, prec = levels(step, TNum.of(1), n, prec={2: 64, 3: 64}, log=log)
    print("final precision", prec)
    # independent check of level 3 from the exact level 2, by modular exponentiation
    T2 = states[2].exact
    t3 = states[3]
    M = modulus(t3.prec)
    e = 2 + 2 * T2
    big_mod = pow(4, e, 3 * M)
    r = 1                                        # 4^e = 1 mod 3
    want = ((big_mod - r) % (3 * M)) // 3 + (T2 % 3 + 1)
    assert t3.res % M == want % M
    print("level 3 checked by modular exponentiation from the exact level 2: agrees mod %s" % t3.prec)


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "test"
    if cmd == "test":
        selftest(int(sys.argv[2]) if len(sys.argv) > 2 else 3000)
    elif cmd == "demo":
        demo(int(sys.argv[2]) if len(sys.argv) > 2 else 14)
    else:
        print(__doc__)
