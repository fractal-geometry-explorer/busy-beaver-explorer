"""Does an oversized block ever halt the machine?  Follows the epoch map (epoch_map.py, README) to queue entries
number 10^50, 10^250 and further.  Everything here is conditional on that map, which is checked but not proved.

    python3 oversized.py run C 700          # start state A, C or E; first 700 entries as exact integers; stops at a halt
    python3 oversized.py probe C FILE       # compare with a direct run: FILE has lines "entry level parity" (far_map.cpp probe)

Why this is possible.  In the epoch map every new entry is at most 3 times the sum of all earlier ones, except the last
top of a three-epoch split, which is 7 times (28 s after s, s and 2 s).  By the size argument only such an oversized entry
can meet the halting case e >= 2G(j+2).  The first few hundred entries (exact integers) already fix, through the epochs
they cause, where the oversized entries are and the sizes of all entries up to there:

  * phases(): between two events the pushed tops are alternately 3 and 1 times the sum so far, and all have one parity.
    So log2 of entry number 10^250 is known to hundreds of digits.
  * Reading a long phase, the level j rises by a periodic pattern while j is far above the entry read, and is jumped over.
    When the entry read catches up with level j (only in phases of even entries), the pair (entry, level) moves by a
    rotation, log_phi(8) per two entries, and forgets its past, except for one bit: the state is one of two functions
    that differ by a shift of 3 levels (table two_ways()).  The bit is read off when the phase catches up and used again
    at its end.  This last step is an observation from 60,000 entries, not a proof.
  * The last entries before an oversized one, and that one, are read one by one.

Comparisons are made on 60-bit mantissas; a comparison with the halting bound closer than 10^-9 would stop the script.
"""
import sys
from collections import Counter
from decimal import Decimal, getcontext

from epoch_map import G, START, fib, next_state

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
    """Level j and remainder x (as a fraction of F(j), with exact parity), just before a new entry is read."""
    def __init__(self, j, x, xp):
        self.j, self.x, self.xp, self.worst = j, x, xp, 0

    def read(self, d, lg, ep, limit=True):
        """Use up an entry with log2(entry) - log2(F(0)) = d and parity ep; j counts from the same zero as d."""
        while True:
            while self.x > 1:
                self.x, self.xp, self.j = (self.x - 1) / PHI, self.xp ^ ODD[self.j % 3] ^ 1, self.j + 1
            self.j += 1
            if self.xp == ODD[(self.j - 1) % 3]:                     # merge
                self.x, self.xp = pow2(d - self.j * lg), ep ^ 1
                return
            self.worst = r = pow2(d - (self.j + 2) * lg) / 2         # x = 0: entry against 2 F(j+2)
            assert abs(r - 1) > 1e-9
            if r > 1:
                raise Halt(r)
            ep, self.x, self.xp = ep ^ 1, 0., 1


def pow2(d):
    k = d >> Q
    return 0. if k < -900 else 2. ** k * 2. ** ((d & (1 << Q) - 1) / 2 ** Q)


class Run:
    def __init__(self, a, n):
        self.entries = exact(a, n)
        self.a, self.P = a, 2 * n + 1200                             # the index of the last oversized entry is below 2^(2n)
        getcontext().prec = int(self.P * .302) + 60
        self.ln2, one = Decimal(2).ln(), 1 << self.P
        self.LG = int(((1 + Decimal(5).sqrt()) / 2).ln() / self.ln2 * one)
        self.F0 = 4 * self.LG - int(Decimal(5).sqrt().ln() / self.ln2 * one)   # F(j) = phi^(j+4) / sqrt 5
        self.lg = self.LG >> self.P - Q
        self.l3, self.l7 = (int(Decimal(v).ln() / self.ln2 * (1 << Q)) for v in (3, 7))
        self.two_ways()

    def log2(self, v):
        return int(Decimal(v).ln() / self.ln2 * (1 << self.P)) - self.F0

    # A window is (K, d): levels count from K (a multiple of 6), d = log2(sum before the entry) on that scale, Q bits.
    def local(self, t, R):
        K = t.j // 6 * 6
        t.j -= K
        return K, R - K * self.LG >> self.P - Q

    def climb(self, t, d, q, n, par, rec=None):
        """Read n entries of a climb, starting with its q-th; d = local log2 of the sum before entry q."""
        for i in range(q, q + n):
            if i & 1:
                t.read(d, self.lg, par[1])
                d += 1 << Q
            else:
                if rec is not None:
                    rec.append(self.key(d, t))
                t.read(d + self.l3, self.lg, par[0])
                d += 2 << Q
        return d

    def key(self, d, t):
        th = (d << 20) // self.lg
        return th * 200 >> 20, round((th - (t.j << 20)) / 2 ** 18), t.xp     # (log_phi of the sum in 1/200, its offset, parity)

    def two_ways(self):
        self.table, t, d, rec = {}, Tail(100, .3, 1), 100 * self.lg, []
        d = self.climb(t, d, 0, 600, (0, 0))
        self.climb(t, d, 0, 60000, (0, 0), rec)
        for b, off, xp in rec:
            self.table.setdefault(b % 1200, Counter())[off, xp] += 1

    def way(self, rec):
        n = [0, 0]
        for b, off, xp in rec:
            u, v = ((off, xp) in self.table.get((b + c) % 1200, ()) for c in (0, 600))
            n[0] += u and not v
            n[1] += v and not u
        assert min(n) * 20 <= max(n) and max(n) > 40, n
        return n[1] > n[0]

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
        t = Tail(j, pow2(self.log2(x) - j * self.LG >> self.P - Q), x & 1)
        for i in range(p0, first):
            K, d = self.local(t, self.log2(self.entries[i]))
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
            self.phase(t, R, hi - lo, par)
            R += 3 * one * ((hi - lo) // 2)
            self.end = hi, t, R

    def phase(self, t, R, m, par):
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
                d = self.climb(t, d, q, 1500, par)
                rec = []
                d = self.climb(t, d, q, 600, par, rec)
                q += 2100
                if t.j * self.lg - d >> Q > 8:
                    t.j += K
                    continue
                c, q = self.way(rec), m - 3000
                for xp in (0, 1):
                    S = R + 3 * one * (q // 2)
                    u, rec = Tail(S // self.LG, .2, xp), []
                    K, d = self.local(u, S)
                    d = self.climb(u, d, q, 1500, par)
                    self.climb(u, d, q, 600, par, rec)
                    u.j += K
                    if self.way(rec) == c:
                        t.j, t.x, t.xp = u.j, u.x, u.xp
                        break
                else:
                    raise AssertionError("way lost")
                q += 2100
            else:
                n = min(40, m - q)
                self.climb(t, d, q, n, par)
                t.j, q = t.j + K, q + n


def show(v):
    s = str(v)
    return s if len(s) < 16 else f"{s[0]}.{s[1:4]}e{len(s) - 1}"


def run(a, n):
    far = near = 0
    for i, p, gap, r, halted in Run(a, n).follow():
        if halted:
            print(f"start {a}: HALT when entry {show(i)} is read (pushed while entry {p} was read): e / (2 G(j+2)) = {r:.6f}")
            break
        far, near = far + (gap > 20), near + (gap <= 20)
        if gap <= 20:
            print(f"start {a}: entry {show(i)} (pushed at {p}) is read near the bound and goes on, last ratio {r:.4f}")
    else:
        print(f"start {a}: no halt while the entries pushed by the first {n} are read")
    print(f"start {a}: {far} other oversized entries read far below the bound")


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
