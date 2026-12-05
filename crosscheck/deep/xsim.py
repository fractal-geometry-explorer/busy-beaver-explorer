"""xsim: a second, independent accelerated simulator that can stop at an exact step count.

Written for the cross-check of the deep no-halt bounds (crosscheck/deep/README.md).  It shares no code with
tools/py/bbtools/rleaccel*.py, tools/c/rleaccel.cpp, tools/py/bbtools/regaccel.py or tools/lean/TM/RSim.lean.

Model.  The tape is cut into blocks of K cells and run-length coded: each side of the head is a stack of runs
[block, count] (nearest run last; an empty stack is blank tape).  The head sits between two blocks and faces one of
them (d = +1: the block to its right, d = -1: the block to its left).  A macro step runs the machine inside the
block it faces until it leaves the block.  If it leaves on the far side in the same state, every block of that run
behaves the same, so the whole run is crossed at once (a chain step).

Jumps.  After each macro step the shape (state, direction, the blocks of all runs, without counts) is recorded.
When a shape comes back three times at equal spacing P with the counts changing by the same vector d both times,
one period is run symbolically: each count becomes a linear form a + b*x + c*y (x = periods done, y = periods left;
b = d_k for growing runs, c = -d_k for shrinking ones).  Every decision of the symbolic run (which block is read,
whether a run is crossed whole, whether a run is used up) must be the same for all x >= 0, y >= 1, or the jump is
refused.  If the run ends in the shape with every count at (x + 1, y - 1), that proves the period for every x, y,
and J periods are applied with the exact step count sum_{j<J} s(j, J - j).

Exact stops.  run(targets) reports the configuration at each target step count exactly: a jump is cut to the
largest number of whole periods that fits, a chain step to the largest number of whole blocks, and the rest is run
cell by cell inside one block.  The configuration is reported as cfghash.cfg_hash (independent of the tape format).

usage: python3 xsim.py MACHINE K SECONDS                 run and print the depth reached
       python3 xsim.py MACHINE K SECONDS --targets FILE   FILE: one target per line (decimal or 0x hex); prints
                                                           "target hash" for each one reached
"""
import sys
import time

try:
    from gmpy2 import mpz, isqrt
except ImportError:                      # slower, same results
    from math import isqrt
    mpz = int

from cfghash import cfg_hash


def parse(m):
    T = {}
    for q, row in enumerate(m.split("_")):
        for s in (0, 1):
            t = row[3 * s:3 * s + 3]
            T[(q, s)] = None if t[0] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    return T


class Fail(Exception):
    pass


class Machine:
    def __init__(self, m, K):
        self.T = parse(m)
        self.K = K
        self.memo = {}

    def cells(self, blk):
        K = self.K
        return [(blk >> (K - 1 - i)) & 1 for i in range(K)]

    def blk(self, cells):
        v = 0
        for c in cells:
            v = 2 * v + c
        return v

    def enter(self, q, blk, d):
        """the machine enters block blk in state q moving in direction d (from the left if d = +1).
        ('ok', new block, state, direction it leaves in, steps) | ('halt', steps including the halting one) | ('loop',)"""
        key = (q, blk, d)
        r = self.memo.get(key)
        if r is not None:
            return r
        K = self.K
        c = self.cells(blk)
        p = 0 if d == 1 else K - 1
        n = 0
        seen = set()
        while True:
            if (q, p, tuple(c)) in seen:
                r = ("loop",)
                break
            seen.add((q, p, tuple(c)))
            t = self.T[(q, c[p])]
            if t is None:
                r = ("halt", n + 1)
                break
            c[p], mv, q = t
            p += mv
            n += 1
            if p < 0 or p >= K:
                r = ("ok", self.blk(c), q, 1 if p >= K else -1, n)
                break
        self.memo[key] = r
        return r

    def inside(self, q, blk, d, steps):
        """run `steps` steps inside the block (fewer than it takes to leave it): (cells, head position, state)"""
        c = self.cells(blk)
        p = 0 if d == 1 else self.K - 1
        for _ in range(steps):
            c[p], mv, q = self.T[(q, c[p])]
            p += mv
        assert 0 <= p < self.K
        return c, p, q


def push(side, blk, cnt, add):
    """put cnt copies of blk next to the head on this side (merging with an equal run)"""
    if side and side[-1][0] == blk:
        side[-1][1] = add(side[-1][1], cnt)
    elif side or blk != 0:
        side.append([blk, cnt])


def iadd(a, b):
    return a + b


# ---- linear forms a + b*x + c*y as tuples; valid for x >= 0, y >= 1 with b, c >= 0 ----
def ladd(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def lmin(u):
    return u[0] + u[2]          # the least value, at x = 0, y = 1


class Sim:
    def __init__(self, m, K, margin=8):
        self.M = Machine(m, K)
        self.K = K
        self.q = 0
        self.d = 1
        self.L = []
        self.R = []
        self.n = mpz(0)
        self.nmacro = 0
        self.end = None              # None, ('halt', n), ('nonhalt', why)
        self.margin = margin
        self.njumps = 0
        self.reset_hist()

    def reset_hist(self):
        self.hist = []               # (shape, counts, n) per macro step since the last jump
        self.where = {}

    def copy(self):
        s = Sim.__new__(Sim)
        s.__dict__.update(self.__dict__)
        s.L = [r[:] for r in self.L]
        s.R = [r[:] for r in self.R]
        return s

    # ---- configuration hash ----
    def hash_parts(self, lpre, rpre):
        """hash with extra cells next to the head: lpre (nearest first) on the left, rpre (head's cell first)"""
        M = self.M
        lr = [(tuple(lpre), 1)] + [(tuple(M.cells(b)[::-1]), c) for b, c in reversed(self.L)]
        rr = [(tuple(rpre), 1)] + [(tuple(M.cells(b)), c) for b, c in reversed(self.R)]
        return lr, rr

    def take(self, side):
        """remove one block next to the head from this side and return it"""
        if not side:
            return 0
        b, c = side[-1]
        if c == 1:
            side.pop()
        else:
            side[-1][1] = c - 1
        return b

    def hash_boundary(self):
        s = self.copy()
        if s.d == 1:
            lr, rr = s.hash_parts([], [])
        else:
            c = s.M.cells(s.take(s.L))
            lr, rr = s.hash_parts(c[:-1][::-1], c[-1:])
        return cfg_hash(s.q, lr, rr)

    def hash_inside(self, cells, p, q):
        """self has the block removed; the head is at cell p of it"""
        lr, rr = self.hash_parts(cells[:p][::-1], cells[p:])
        return cfg_hash(q, lr, rr)

    # ---- one macro step, concrete; with `limit`, stop exactly when n reaches limit and return the hash ----
    def step(self, limit=None):
        side, other = (self.R, self.L) if self.d == 1 else (self.L, self.R)
        if side:
            blk, cnt = side[-1]
        else:
            blk, cnt = 0, None
        r = self.M.enter(self.q, blk, self.d)
        if r[0] == "halt":
            if limit is not None and self.n + r[1] > limit:
                return self.partial(side, blk, limit - self.n)
            self.n += r[1]
            self.end = ("halt", self.n)
            return None
        if r[0] == "loop":
            self.end = ("nonhalt", "loop inside a block")
            return None
        _, nb, nq, nd, s = r
        if nq == self.q and nd == self.d:
            if cnt is None:
                if limit is None:
                    self.end = ("nonhalt", "runs off into blank tape")
                    return None
                k = (limit - self.n) // s
                push(other, nb, k, iadd)
                self.n += k * s
                return self.partial(side, 0, limit - self.n)
            if limit is not None and self.n + cnt * s > limit:
                k = (limit - self.n) // s
                side[-1][1] = cnt - k
                if k:
                    push(other, nb, k, iadd)
                self.n += k * s
                return self.partial(side, blk, limit - self.n)
            side.pop()
            push(other, nb, cnt, iadd)
            self.n += cnt * s
        else:
            if limit is not None and self.n + s > limit:
                return self.partial(side, blk, limit - self.n)
            self.take(side)
            push(other if nd == self.d else side, nb, mpz(1), iadd)
            self.q, self.d = nq, nd
            self.n += s
        self.nmacro += 1
        if limit is not None and self.n == limit:
            return self.hash_boundary()
        return None

    def partial(self, side, blk, rem):
        """stop rem steps into the block blk next to the head on `side` (fewer than it takes to leave it)"""
        cells, p, q = self.M.inside(self.q, blk, self.d, rem)
        self.take(side)
        self.n += rem
        return self.hash_inside(cells, p, q)

    # ---- shapes and periods ----
    def shape(self):
        return (self.q, self.d, tuple(b for b, _ in self.L), tuple(b for b, _ in self.R))

    def counts(self):
        return [c for _, c in self.L] + [c for _, c in self.R]

    def record(self):
        sh = self.shape()
        cs = self.counts()
        i = len(self.hist)
        self.hist.append((sh, cs, self.n))
        prev = self.where.setdefault(sh, [])
        prev.append(i)
        if len(prev) > 40:
            del prev[0]
        if len(self.hist) > 300000:
            self.reset_hist()
            return None
        tried = 0
        for i1 in reversed(prev[:-1]):
            P = i - i1
            i2 = i1 - P
            if i2 < 0:
                break
            if self.hist[i2][0] != sh:
                continue
            c1, c2 = self.hist[i1][1], self.hist[i2][1]
            dd = [a - b for a, b in zip(cs, c1)]
            if dd != [a - b for a, b in zip(c1, c2)] or not any(dd):
                continue
            tried += 1
            if tried > 4:
                break
            jp = self.prove(P, dd)
            if jp is not None:
                return jp
        return None

    def prove(self, P, dd):
        """symbolic run of one period; returns (J, list of count forms, step form) or None"""
        cs = self.counts()
        dec = [(c - self.margin) // (-d) for c, d in zip(cs, dd) if d < 0]
        if not dec:
            return ("forever", None, None)
        J = min(dec) - 1
        if J < 2:
            return None
        forms = [(c, d, 0) if d >= 0 else (c + d * J, 0, -d) for c, d in zip(cs, dd)]
        nL = len(self.L)
        L = [[b, f] for (b, _), f in zip(self.L, forms[:nL])]
        R = [[b, f] for (b, _), f in zip(self.R, forms[nL:])]
        try:
            q, d, L, R, steps = self.symrun(self.q, self.d, L, R, P)
        except Fail:
            return None
        if (q, d) != (self.q, self.d) or [b for b, _ in L] != [b for b, _ in self.L] \
                or [b for b, _ in R] != [b for b, _ in self.R]:
            return None
        want = [(a + b - c, b, c) for a, b, c in forms]
        if [f for _, f in L] + [f for _, f in R] != want:
            return None
        return (J, forms, steps)

    def symrun(self, q, d, L, R, P):
        steps = (0, 0, 0)
        M = self.M
        for _ in range(P):
            side, other = (R, L) if d == 1 else (L, R)
            if not side:
                raise Fail
            blk, cnt = side[-1]
            r = M.enter(q, blk, d)
            if r[0] != "ok":
                raise Fail
            _, nb, nq, nd, s = r
            if nq == q and nd == d:
                side.pop()
                push(other, nb, cnt, ladd)
                steps = ladd(steps, (cnt[0] * s, cnt[1] * s, cnt[2] * s))
            else:
                a, b, c = cnt
                if lmin(cnt) < 1:
                    raise Fail
                if (a - 1, b, c) == (0, 0, 0):
                    side.pop()
                elif lmin((a - 1, b, c)) >= 1:
                    side[-1][1] = (a - 1, b, c)
                else:
                    raise Fail
                push(other if nd == d else side, nb, (1, 0, 0), ladd)
                q, d = nq, nd
                steps = ladd(steps, (s, 0, 0))
        return q, d, L, R, steps

    @staticmethod
    def jsteps(st, J, Jp):
        """steps of the first Jp of J periods: sum_{j<Jp} st(j, J - j)"""
        a, b, c = st
        return a * Jp + b * (Jp * (Jp - 1) // 2) + c * (Jp * J - Jp * (Jp - 1) // 2)

    def apply_jump(self, J, forms, Jp):
        """apply Jp of the J proved periods"""
        vals = [a + b * Jp + c * (J - Jp) for a, b, c in forms]
        nL = len(self.L)
        for r, v in zip(self.L, vals[:nL]):
            r[1] = mpz(v)
        for r, v in zip(self.R, vals[nL:]):
            r[1] = mpz(v)
        self.njumps += 1
        self.reset_hist()

    def fit(self, st, J, rem):
        """the largest Jp <= J with jsteps(st, J, Jp) <= rem"""
        a, b, c = st
        A = b - c                                   # 2*S(x) = A x^2 + Bc x
        Bc = 2 * a - b + 2 * c * J + c
        if A == 0:
            x = (2 * rem) // Bc
        elif A > 0:
            D = Bc * Bc + 8 * A * rem
            x = (isqrt(D) - Bc) // (2 * A)
        else:
            D = Bc * Bc + 8 * A * rem
            x = J if D < 0 else (Bc - isqrt(D)) // (-2 * A)
        x = max(0, min(J, x))
        while x < J and self.jsteps(st, J, x + 1) <= rem:
            x += 1
        while x > 0 and self.jsteps(st, J, x) > rem:
            x -= 1
        return x

    # ---- the run ----
    def exact(self, target):
        """the hash at exactly `target` steps, from a copy (self is unchanged); None if the machine halts first"""
        s = self.copy()
        s.hist = None
        while s.end is None:
            if s.n == target:
                return s.hash_boundary()
            h = s.step(limit=target)
            if h is not None:
                return h
        return None

    def run(self, seconds, targets=(), out=None, max_n=None):
        """run for `seconds`; report the hash at each target (sorted) through out(target, hash)"""
        targets = sorted(targets)
        ti = 0
        t0 = time.time()
        while self.end is None and time.time() - t0 < seconds:
            if max_n is not None and self.n >= max_n:
                break
            while ti < len(targets) and targets[ti] <= self.n:
                # only reached when a target is not ahead of the run (e.g. a target of 0)
                out(targets[ti], self.exact(targets[ti]) if targets[ti] == self.n else None)
                ti += 1
            # the next move: a jump if one is proved, else a macro step
            jp = self.record() if self.hist is not None else None
            if jp is not None and jp[0] == "forever":
                self.end = ("nonhalt", "a period that repeats forever")
                break
            if jp is not None:
                J, forms, st = jp
                tot = self.jsteps(st, J, J)
                while ti < len(targets) and self.n + tot >= targets[ti]:
                    t = targets[ti]
                    c = self.copy()
                    Jp = c.fit(st, J, t - c.n)
                    c.n += c.jsteps(st, J, Jp)
                    c.apply_jump(J, forms, Jp)
                    out(t, c.exact(t))
                    ti += 1
                self.n += tot
                self.apply_jump(J, forms, J)
                continue
            # a macro step: first the targets it would pass
            while ti < len(targets):
                c = self.copy()
                c.hist = None
                h = c.step(limit=targets[ti])
                if h is None and c.n != targets[ti]:
                    break                    # this step does not reach the target
                out(targets[ti], h if h is not None else c.hash_boundary())
                ti += 1
            self.step()
        return ti


def main(argv):
    sys.set_int_max_str_digits(0)
    m, K, secs = argv[0], int(argv[1]), float(argv[2])
    s = Sim(m, K)
    targets = []
    if "--targets" in argv:
        for line in open(argv[argv.index("--targets") + 1]):
            line = line.split()[0] if line.strip() else ""
            if line:
                targets.append(mpz(int(line, 0)))

    def out(t, h):
        print("T", hex(t), h, flush=True)
    t0 = time.time()
    s.run(secs, targets, out)
    import math
    print("END", m, "K", K, "log10", "%.3f" % (math.log10(s.n) if s.n < 10 ** 300 else (s.n.bit_length() * 0.30103)),
          "macro", s.nmacro, "jumps", s.njumps, s.end, "%.1fs" % (time.time() - t0))


if __name__ == "__main__":
    main(sys.argv[1:])
