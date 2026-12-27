"""Does an oversized block ever halt the machine?  Follows the epoch map (epoch_map.py, README) to queue entries
number 10^50, 10^250 and further.  That map is proved in Lean except at three exact sizes (below).  The halts found here
for the starts C and E are Lean theorems (lean/arith in the folder of 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---).

    python3 oversized.py run C 700          # start state A, C or E; first 700 entries as exact integers; stops at a halt
    python3 oversized.py probe C FILE       # compare with a direct run: FILE has lines "entry level parity" (far_map.cpp probe)

Why this is possible.  In the epoch map every new entry is at most 3 times the sum of all earlier ones, except the last
top of a three-epoch split, which is 7 times (28 s after s, s and 2 s).  By the size argument only such an oversized entry
can meet the halting case e >= 2G(j+2).  The first few hundred entries (exact integers) already fix, through the epochs
they cause, where the oversized entries are and the sizes of all entries up to there:

  * phases(): between two events the pushed tops are alternately 3 and 1 times the sum so far, and all have one parity.
    So log2 of entry number 10^250 is known to hundreds of digits.
  * Reading a long phase, the level j rises by a periodic pattern while j is far above the entry read, and is jumped over.
    When the entry read catches up with level j (only in phases of even entries), the state before each pair of entries
    is a function T of the size of the entry, or T shifted by 3 levels.  section.py proves this by an exact finite check.
    So the state at the end of the phase follows from the size there and the shift.
  * The last entries before an oversized one, and that one, are read one by one.

Rounding.  Sizes are compared as 60-bit mantissas and without lower-order terms.  This is safe if no size compared is very
close to its bound: every single comparison is asserted to be off by more than 10^-9, and for the stretches covered by T
clear() bounds the distance from below by a continued-fraction argument (Baker-Davenport).  The same bounds rule out the
exact sizes e = G(j), G(j)+1, G(j+2)-1, G(j+2), 2G(j+2)-1 at x = 0, for which the map has no rule.
"""
import math
import sys
from decimal import Decimal, getcontext, localcontext

from epoch_map import G, START, fib, next_state
from section import section

ODD = [fib(j) & 1 for j in range(3)]            # parity of F(j) and of G(j), by j mod 3
PHI = (1 + 5 ** .5) / 2
Q = 400                                         # bits after the point in local windows


def exact(a, n):
    """The first n entries of the queue, as pushed."""
    es, x, j = START[a]
    b, s, p = list(es[::-1]), sum(es), 0
    pushed = b[:]
    while len(b) < n:
        e = b[p]
        kind, k, new = next_state(([s - e, e], x, j))
        b += new[0][:k][::-1]
        pushed += new[0][:k][::-1]
        s += sum(new[0][:k])
        if kind == "merge":
            p, s = p + 1, s - e
        elif kind != "up" and kind != "down":
            b[p], s = b[p] + 1, s + 1
        x, j = new[1], new[2]
    return pushed


def phases(a, entries):
    """Yield (first, last+1, parities, factors, p): the entries pushed at one event, or in one climb (x going up by twos),
    where parities and factors (top / sum before it) have period 2.  p is the entry being read, from the exact list."""
    es, x, j = START[a]
    b, idx, p, sp = entries[:], len(es), 0, sum(es) & 1
    while p < len(b):
        g, e = G(j), b[p]
        if 0 < x < g:
            m, y, par = (g - x + 1) // 2, x, []
            for _ in range(2):                                      # down, up; the parities repeat from the start
                t = 3 * sp + y + g & 1
                u = sp + t + y + G(j - 1) + 3 & 1
                par.append((t, u))
                sp = sp + t + u & 1
                y += 2
            assert par[0] == par[1] and sp == (sp + 2 * sum(par[0])) & 1
            sp = (sp + m * sum(par[0])) & 1
            yield idx, idx + 2 * m, par[0], (3, 1), p
            idx, x = idx + 2 * m, x + 2 * m
            continue
        kind, k, new = next_state(([0, e], x, j))
        assert k, (kind, p)
        tops, mult = {"up": ([sp + x], (1,)), "merge": ([sp + x + fib(j + 1)], (1,)), "carry": ([3 * sp + g], (3,)),
                      "split": ([sp, G(j - 1) + 1], (1, 3)) if k == 2 else ([sp, g + 1, 1], (1, 1, 7))}[kind]
        par = tuple(t & 1 for t in tops)
        yield idx, idx + k, par, mult, p
        idx, sp = idx + k, sp + sum(par) & 1
        if kind == "merge":
            p, sp = p + 1, sp + e & 1
        elif kind != "up":
            b[p], sp = e + 1, sp ^ 1
        x, j = new[1], new[2]


class Halt(Exception):
    pass


class Tail:
    least = 1.                                                       # the closest comparison so far, as |ratio - 1|

    def off(self, r):
        d = abs(r - 1)
        assert d > 1e-9
        Tail.least = min(Tail.least, d)

    """Level j and remainder x (as a fraction of F(j), with exact parity), just before a new entry is read."""
    def __init__(self, j, x, xp):
        self.j, self.x, self.xp, self.worst = j, x, xp, 0

    def read(self, d, lg, ep, limit=True):
        """Use up an entry with log2(entry) - log2(F(0)) = d and parity ep; j counts from the same zero as d."""
        while True:
            while True:
                self.off(self.x)
                if self.x < 1:
                    break
                self.x, self.xp, self.j = (self.x - 1) / PHI, self.xp ^ ODD[self.j % 3] ^ 1, self.j + 1
            self.j += 1
            if self.xp == ODD[(self.j - 1) % 3]:                     # merge
                self.x, self.xp = pow2(d - self.j * lg), ep ^ 1
                return
            self.worst = r = pow2(d - (self.j + 2) * lg) / 2         # x = 0: entry against 2 F(j+2), F(j+2) and F(j)
            for v in (r, 2 * r, 2 * r * PHI ** 2):
                self.off(v)
            if r > 1:
                raise Halt(r)
            ep, self.x, self.xp = ep ^ 1, 0., 1


def pow2(d):
    k = d >> Q
    return 0. if k < -900 else 2. ** k * 2. ** ((d & (1 << Q) - 1) / 2 ** Q)


class Run:
    def __init__(self, a, n):
        self.entries = exact(a, n)
        self.a, self.P = a, 4 * n + 1200                             # entry numbers stay below about 2^(1.6 n)
        getcontext().prec = int(self.P * .302) + 60
        self.ln2, one = Decimal(2).ln(), 1 << self.P
        self.LG = int(((1 + Decimal(5).sqrt()) / 2).ln() / self.ln2 * one)
        self.F0 = 4 * self.LG - int(Decimal(5).sqrt().ln() / self.ln2 * one)   # F(j) = phi^(j+4) / sqrt 5
        self.lg = self.LG >> self.P - Q
        with localcontext() as c:
            c.prec = 300
            self.l3, self.l7 = (int(Decimal(v).ln() / +self.ln2 * (1 << Q)) for v in (3, 7))
        self.closest = (0, 0, 0)
        self.prepare()

    def rough(self, v):
        """log2(v) - log2 F(0), good to about 2 Q bits: enough for a single small entry"""
        with localcontext() as c:
            c.prec = 300
            return (int(Decimal(v).ln() / +self.ln2 * (1 << 2 * Q)) << self.P - 2 * Q) - self.F0

    def log2(self, v):
        return int(Decimal(v).ln() / self.ln2 * (1 << self.P)) - self.F0

    # A window is (K, d): levels count from K (a multiple of 6), d = log2(sum before the entry) on that scale, Q bits.
    def local(self, t, R):
        K = t.j // 6 * 6
        t.j -= K
        return K, R - K * self.LG >> self.P - Q

    def climb(self, t, d, q, n, par):
        """Read n entries of a climb, starting with its q-th; d = local log2 of the sum before entry q."""
        for i in range(q, q + n):
            if i & 1:
                t.read(d, self.lg, par[1])
                d += 1 << Q
            else:
                t.read(d + self.l3, self.lg, par[0])
                d += 2 << Q
        return d

    def prepare(self):
        """T as a list (log_phi s, level, parity), sizes in units of F(0); constants and convergents for clear()."""
        self.phi_per_bit = (1 << self.P) / self.LG
        log = lambda r: math.log2(float(r.a) + float(r.b) * 5 ** .5) * self.phi_per_bit
        zero = 4 - math.log2(5) / 2 * self.phi_per_bit               # log_phi F(0)
        self.T = sorted(((log(e) - zero) % 6, j - 6 * int((log(e) - zero) // 6), xp) for e, j, xp in section())
        a, b = 3 << self.P, self.LG                                  # 3 / log2 phi: levels per pair of entries
        self.conv, h, k = [], (0, 1), (1, 0)
        self.rot = (a << self.P) // b
        while b and k[1] < 1 << self.P // 2:
            c = a // b
            a, b, h, k = b, a - c * b, (h[1], c * h[1] + h[0]), (k[1], c * k[1] + k[0])
            self.conv.append(k[1])
        two, three = (1 << 2 * self.P) // self.LG, (int(Decimal(3).ln() / self.ln2 * (1 << self.P)) << self.P) // self.LG
        self.consts = 0, two, three, 2 * two                         # log_phi of 1, 2, 3, 4

    def at(self, d):
        """T at local log2 d: (level, parity)"""
        th = d / self.lg
        n, th = int(th // 6), th % 6
        j, xp = self.T[-1][1] - 6, self.T[-1][2]
        for e, a, b in self.T:
            assert abs(e - th) > 1e-9
            if e < th:
                j, xp = a, b
        return j + 6 * n, xp

    def clear(self, R, m, lo):
        """No size met in a climb of m entries is near a bound: c s 8^n / F(l) stays away from 1 for n <= m/2, all levels l,
        and c = 1/2 (x), 3, 4 (entries), 3/2, 2 (entries, halved).  Baker-Davenport: with |q rot - integer| = u,
        |n rot + beta - integer| >= (|q beta - integer| - n u) / q for every n."""
        one, n = 1 << self.P, m // 2 + 1
        base = (R << self.P) // self.LG
        dist = lambda v: min(v % one, -v % one)
        for c, sg in ((1, -1), (2, 1), (3, 1), (4, 1), (2, 2)):
            k = self.consts
            beta = base + {(1, -1): -k[1], (2, 1): k[1], (3, 1): k[2], (4, 1): k[3], (2, 2): k[2] - k[1]}[c, sg]
            for q in self.conv:
                if q < 8 * n:
                    continue
                v = dist(q * beta) - n * dist(q * self.rot) - 64 * q * (lo + m)      # the last term covers rounding
                if v > 0:
                    bits = self.P - (v // q).bit_length() + 1
                    break
            else:
                raise AssertionError("not cleared")
            assert bits + 20 < lo                                    # lower-order terms are below 2^-lo
            self.closest = max(self.closest, (bits / lo, bits, lo))

    def follow(self, stop=None):
        """Read the queue.  Yields (entry number, p, gap in bits, ratio, halted) for each oversized entry."""
        es, x, j = START[self.a]
        b = self.entries[:]
        ph = [r for r in phases(self.a, b) if r[1] > 200]
        first = ph[0][0]
        p, p0 = 0, min(150, first)
        while p < p0:                                                # the first entries, exactly
            g, e = G(j), b[p]
            if 0 < x < g:
                x += 2 * ((g - x + 1) // 2)
                continue
            kind, _, new = next_state(([0, e], x, j))
            assert new, kind
            if kind == "merge":
                p += 1
            elif kind != "up":
                b[p] += 1
            x, j = new[1], new[2]
        x, j = x - G(j) - 1, j + 1
        t = Tail(j, pow2(self.rough(x) - j * self.LG >> self.P - Q), x & 1)
        for i in range(p0, first):
            K, d = self.local(t, self.rough(self.entries[i]))
            t.read(d, self.lg, self.entries[i] & 1)
            t.j += K
        R = self.log2(sum(self.entries[:first]))                     # log2 of the sum of all entries so far, less log2 F(0)
        one = 1 << self.P
        for lo, hi, par, mult, p in ph:
            if stop is not None and hi > stop:                       # for probe(): stop inside a climb
                if lo >= stop or mult != (3, 1):
                    break
                hi = lo + (stop - lo) // 2 * 2
            if mult != (3, 1):
                for i, (r, ep) in enumerate(zip(mult, par)):
                    K, d = self.local(t, R)
                    gap, t.worst = (t.j * self.lg - d) >> Q, 0
                    try:
                        t.read(d + {1: 0, 3: self.l3, 7: self.l7}[r], self.lg, ep)
                    except Halt as h:
                        yield lo + i, p, gap, h.args[0], True
                        return
                    t.j += K
                    R += one * (r.bit_length())                      # 1 + r = 2, 4, 8
                    if r == 7:
                        yield lo + i, p, gap, t.worst, False
                continue
            self.phase(t, R, hi - lo, par, lo)
            R += 3 * one * ((hi - lo) // 2)
            self.end = hi, t, R

    def phase(self, t, R, m, par, lo):
        """Read one climb of m entries; R = log2 of the sum before it."""
        q, one = 0, 1 << self.P
        while q < m:                                                 # q is even here
            S = R + 3 * one * (q // 2)
            gap = t.j * self.LG - S
            K, d = self.local(t, S)
            if gap >> self.P > 150 and m - q > 200:                  # far above the entries: periodic
                d = self.climb(t, d, q, 24, par)
                j1, sig = t.j, (t.xp, t.j % 3)
                self.climb(t, d, q + 24, 24, par)
                assert (t.xp, t.j % 3) == sig
                n, t.j, q = t.j - j1, t.j + K, q + 48
                gain, k = n * self.LG - 36 * one, (m - q - 60) // 24
                if gain < 0:
                    k = min(k, (gap - 150 * one) // -gain)
                if k > 0:
                    t.j, q = t.j + k * n, q + 24 * k
            elif par == (0, 0) and m - q > 9000 and gap >> self.P <= 8:     # caught up: remember which way
                d = self.climb(t, d, q, 200, par)
                q += 200
                way = None
                for shift in (0, 3):
                    j, xp = self.at(d - shift * self.lg)
                    if (j + shift, xp) == (t.j, t.xp):
                        way = shift
                t.j += K
                if way is None:                                      # not caught up yet
                    continue
                self.clear(S, m - q + 200, lo)
                q = m - 400
                S = R + 3 * one * (q // 2)
                K = S // self.LG // 6 * 6
                d = S - K * self.LG >> self.P - Q
                t.j, t.xp = self.at(d - way * self.lg)
                t.j, t.x = t.j + K + way, pow2(d - (t.j + way) * self.lg) / 2
            else:
                n = min(40, m - q)
                self.climb(t, d, q, n, par)
                t.j, q = t.j + K, q + n


def show(v):
    s = str(v)
    return s if len(s) < 16 else f"{s[0]}.{s[1:4]}e{len(s) - 1}"


def run(a, n):
    far = near = 0
    c = Run(a, n)
    for i, p, gap, r, halted in c.follow():
        if halted:
            print(f"start {a}: HALT when entry {show(i)} is read (pushed while entry {p} was read): e / (2 G(j+2)) = {r:.6f}")
            break
        far, near = far + (gap > 20), near + (gap <= 20)
        if gap <= 20:
            print(f"start {a}: entry {show(i)} (pushed at {p}) is read near the bound and goes on, last ratio {r:.4f}")
    else:
        print(f"start {a}: no halt while the entries pushed by the first {n} are read")
    print(f"start {a}: {far} other oversized entries read far below the bound")
    print(f"start {a}: closest single comparison {Tail.least:.2g}; in the long stretches every size is off its bounds by more than "
          f"2^-{c.closest[1]} from entry {show(c.closest[2])} on (needed: about 2^-{show(c.closest[2])})")


def probe(a, name):
    r, good, near = Run(a, 700), 0, 0
    for line in open(name):
        i, j, xp = map(int, line.split()[:3])
        if i < 2000:
            continue
        for c in (i, i + 1):
            for _ in r.follow(c):
                pass
            n, t, R = r.end
            if n == i:
                assert (t.j, t.xp) == (j, xp), (i, j, xp, t.j, t.xp)
                good, near = good + 1, near + (t.j * r.LG - R >> r.P < 8)
                break
    print(f"start {a}: level and parity agree with the direct run at {good} entries, {near} of them near the bound")


if __name__ == "__main__":
    sys.set_int_max_str_digits(10 ** 6)
    {"run": lambda: run(sys.argv[2], int(sys.argv[3])), "probe": lambda: probe(sys.argv[2], sys.argv[3])}[sys.argv[1]]()
