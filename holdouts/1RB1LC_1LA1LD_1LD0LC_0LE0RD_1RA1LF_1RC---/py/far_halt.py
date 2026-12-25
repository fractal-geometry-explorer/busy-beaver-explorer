"""Is the machine halted by an oversized block pushed very late?  Continues oversized.py to blocks whose number has 10^8 digits.

    python3 far_halt.py START PHASES U.bin PREC [N]     # needs gmpy2; S_<START>_<entry>.bin in the current directory

PHASES is the output of c/far_phases, U.bin that of c/log_phi2 (PREC bits), S_*.bin come from c/entry_sum (for every entry
read in the part of PHASES that is used; if a file is missing and the entry is small, the sum is computed here).  The file is
followed from the last `K` line before the oversized entry pushed at entry N, or from the first `K` line if N is not given.

oversized.py steps through all entries up to the one of interest.  Here nothing before the last climb matters:

1. Number of entries.  x + F(j+1) grows by exactly 1 with every push that uses up no entry.  So when p entries are used up,
   with the sum S(p), and x was 0 z times on the present one, x + F(j+1) - S(p) - p + z + K entries have been pushed (K is
   fixed by the start).  At the end of a climb x is G(j) or G(j) + 1.  This gives entry numbers exactly.
2. Size.  Pushes multiply the sum by 2, 4 or 8, so its logarithm is the number of doublings plus a constant.
3. State.  When the counter has caught up with the entries of a long climb, its level and the parity of x are T(size), or T
   shifted by 3 levels (section.py).  The shift is decided by a parity: level + x + F(level+1) + (sum of all entries up to
   there) is constant modulo 2 along the run, because every push
   moves the level by one, except at merges and splits, where 1. gives the difference.  Its value is read off the start, and
   it is compared again after every climb.
4. From there the few climbs and single entries up to the oversized one are read as in oversized.py.
"""
import os
import sys
import time

import gmpy2
from gmpy2 import mpz

import oversized as O
from epoch_map import START, fib, next_state

Q, W = O.Q, 1 << 2 * O.Q                                         # levels carry 2 Q bits after the point


def raw(name):
    with open(name, "rb") as f:
        return mpz(int.from_bytes(f.read()[4:], "big"))


class Follow:
    def __init__(self, a, u, prec):
        self.a, self.u, self.shift = a, u, prec - 2 * Q
        self.r = O.Run(a, 700)
        es, x, j = START[a]
        self.n0, self.K = len(es), len(es) - x - fib(j + 1)
        self.odd = j + x + fib(j + 1) & 1                        # the parity of 3., before any entry is read
        self.fibs, self.exact = {}, None
        self.u2 = u >> self.shift                                # log_phi 2
        self.c0 = self.constant() * self.u2 >> 2 * Q

    def constant(self):
        """log2(sum) - (number of doublings) - log2 F(0), from the first 900 entries"""
        es, x, j = START[self.a]
        b, s, t, p, n, bits = list(es[::-1]), sum(es), sum(es), 0, len(es), 0
        while n < 900:
            kind, k, new = next_state(([s - b[p], b[p]], x, j))
            tops = new[0][:k][::-1]
            bits += sum(f.bit_length() for f in ((3,) if kind in ("down", "carry") else (1, 3) if k == 2 else (1, 1, 7)[:1 if k == 1 else 3]))
            b, n, s, t = b + tops, n + k, s + sum(tops), t + sum(tops)
            if kind == "merge":
                s, p = s - b[p], p + 1
            elif kind in ("carry", "split"):
                b[p], s = b[p] + 1, s + 1
            x, j = new[1], new[2]
        with O.localcontext() as c:
            c.prec = 300
            return int(O.Decimal(t).ln() / +self.r.ln2 * W) - (bits << 2 * Q) - (self.r.F0 >> self.r.P - 2 * Q)

    def level(self, bits):
        """log_phi(sum / F(0)) after so many doublings"""
        return (mpz(bits) * self.u >> self.shift) + self.c0

    def fib(self, j):
        """F(j), next to the last ones asked for"""
        n, f = j + 4, self.fibs
        if not f or not min(f) <= n <= max(f) + 60:
            f.clear()
            f[n + 1], f[n] = gmpy2.fib2(n + 1)
        while n not in f:
            m = max(f)
            f[m + 1] = f[m] + f[m - 1]
        for k in [k for k in f if k < n - 6]:
            del f[k]
        return f[n]

    def sum(self, p):
        """the sum of the first p entries, as pushed"""
        name = f"S_{self.a}_{p}.bin"
        if os.path.exists(name):
            return raw(name)
        assert p < 10 ** 4, name
        if self.exact is None or len(self.exact) <= p:
            self.exact = [0]
            for e in O.exact(self.a, 2 * p + 100):
                self.exact.append(self.exact[-1] + e)
        return mpz(self.exact[p])

    # One reader: self.t, an O.Tail with the exact level
    def local(self, L):
        """Move the level to a window: (K, local log2 of the sum)"""
        K = self.t.j // 6 * 6
        self.t.j = int(self.t.j - K)
        return K, int((L - K * W) * self.r.lg >> 2 * Q)

    def pairs(self, L, n, par):
        K, d = self.local(L)
        self.r.climb(self.t, d, 0, n, par)
        self.t.j += K

    def single(self, bits, f, ep):
        K, d = self.local(self.level(bits))
        gap, self.t.worst = (self.t.j * self.r.lg - d) >> Q, 0
        self.t.read(d + {1: 0, 3: self.r.l3, 7: self.r.l7}[f], self.r.lg, ep)
        self.t.j += K
        return gap

    def settle(self, end, way):
        """The state after a climb of even entries whose end has so many doublings, if the counter has caught up"""
        L = self.level(end - 600)
        K = L // W // 6 * 6
        d = int((L - K * W) * self.r.lg >> 2 * Q)
        j, xp = self.r.at(d - way * self.r.lg)
        self.t = O.Tail(j + K + way, O.pow2(d - (j + way) * self.r.lg) / 2, xp)
        self.pairs(L, 400, (0, 0))

    def climb(self, bits, m, par):
        """Read a climb of m entries, bits doublings before it"""
        q, t = mpz(0), self.t
        while q < m:
            L = self.level(bits + q // 2 * 3)
            gap = t.j * W - L
            if gap > 216 * W and m - q > 200:                    # far above the entries: periodic
                self.pairs(L, 24, par)
                j, sig = t.j, (t.xp, t.j % 3)
                self.pairs(L + 36 * self.u2, 24, par)
                assert (t.xp, t.j % 3) == sig
                n, q = t.j - j, q + 48
                k, loss = (m - q - 60) // 24, 36 * self.u - (n << self.shift + 2 * Q)
                if loss > 0:
                    k = min(k, (gap - 216 * W << self.shift) // loss)
                if k > 0:
                    t.j, q = t.j + k * n, q + 24 * k
            elif par == (0, 0) and m - q > 9000 and gap <= 12 * W:
                self.pairs(L, 200, par)
                q += 200
                K, d = self.local(L + 300 * self.u2)
                way = [s for s in (0, 3) if self.r.at(d - s * self.r.lg) == (t.j - s, t.xp)]
                t.j += K
                if way:
                    self.settle(bits + m // 2 * 3, way[0])
                    return
            else:
                n = min(40, int(m - q))
                self.pairs(L, n, par)
                q += n

    def parity(self, total):
        return int(self.t.j) + self.t.xp + (fib(int((self.t.j + 1) % 3)) & 1) + total & 1

    def run(self, lines):
        """Read the lines from a climb after which the counter has surely caught up."""
        t0, bits, n = time.time(), None, None
        for w in lines:
            if w[0] == "1":
                ep, f, p = map(int, w[1:4])
                if f == 7:
                    th = float(self.level(bits) % (6 * W) / mpz(W)) if bits else 0
                    print(f"start {self.a}: oversized entry pushed at entry {p}, level {w[4]}; log_phi of the sum before it is {th:.6f} mod 6")
                try:
                    gap = self.single(bits, f, ep)
                except O.Halt as h:
                    print(f"start {self.a}: HALT when it is read, e / (2 G(j+2)) = {h.args[0]:.6f}; its number has "
                          f"{int(gmpy2.floor(gmpy2.log10(gmpy2.mpfr(n)))) + 1} digits  ({time.time() - t0:.0f} s)")
                    return True
                if f == 7:
                    print(f"start {self.a}: read without a halt, the level is", f"{gap} bits" if abs(gap) < 10 ** 6 else f"about 2^{mpz(gap).bit_length()} bits",
                          f"above the sum, last ratio {self.t.worst:.4f}  ({time.time() - t0:.0f} s)")
                bits, n = bits + f.bit_length(), n + 1
                continue
            pt, pu, p, j, end, z, n1, n3, n7, qs = map(int, w[1:])
            S = self.sum(p)
            total = qs - z + int(S & 1) & 1                      # parity of the sum of all entries, the same at both ends (pt = pu)
            m = self.fib(j) - 2 + (end == 1) + self.fib(j + 1) - S - p + z + self.K       # entries at the end of the climb
            pairs, odd = divmod(m - self.n0 - n1 - n3 - n7, 2)
            assert pt == pu and not odd
            now = pairs * 3 + n1 + 2 * n3 + 3 * n7
            if bits is None:
                assert (pt, pu) == (0, 0)
                for way in (0, 3):
                    self.settle(now, way)
                    if self.parity(total) == self.odd:
                        break
                else:
                    raise AssertionError("no shift has the right parity")
            else:
                assert now - bits == (m - n) // 2 * 3
                self.climb(bits, m - n, (pt, pu))
            assert self.parity(total) == self.odd, "parity"
            bits, n = now, m
        return False


def main(a, phases, u, prec, entry=None):
    lines = [l.split() for l in open(phases) if l[0] in "C1K"]
    stop = len(lines)
    if entry is not None:
        stop = next(i for i, w in enumerate(lines) if w[0] == "1" and w[2] == "7" and w[3] == entry) + 1
    k = [i for i, w in enumerate(lines[:stop]) if w[0] == "K"]
    first = k[-1] if entry is not None else k[0]
    Follow(a, raw(u), int(prec)).run([w for w in lines[first - 1:stop] if w[0] != "K"])


if __name__ == "__main__":
    main(*sys.argv[1:])
