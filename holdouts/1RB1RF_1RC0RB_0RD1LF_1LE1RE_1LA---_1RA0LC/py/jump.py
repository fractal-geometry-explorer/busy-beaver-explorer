"""The run of 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC as a map on one number p: from (10)^p D> 0 (10)^11 to the next such tape.

A block-length simulator whose counts are numbers v + a*e with an unknown e.  Every comparison records for which e it comes out the
same.  When the next such tape has p + d + e, all rounds up to the end of that range are jumped over at once.

usage: jump.py P ROUNDS EVERY    e.g. jump.py 163 60 1; prints p (or its log2), and the jumps
"""

import sys, time
from math import gcd

T = [r.split() for r in "1RB 1RF|1RC 0RB|0RD 1LF|1LE 1RE|1LA ---|1RA 0LC".split("|")]
W = ["0", "1", "10"]


class Range:
    """The e for which every comparison so far comes out as it did."""

    lo = None
    hi = None

    def reset(s):
        s.lo = s.hi = None


K = Range()


def num(x):
    return x if type(x) is tuple else (x, 0)


def norm(x):
    return x[0] if x[1] == 0 else x


# numbers: an int, or (v, a) for v + a*e
def add(x, y):
    if type(x) is int and type(y) is int:
        return x + y
    x = num(x)
    y = num(y)
    return norm((x[0] + y[0], x[1] + y[1]))


def mul(k, x):
    return k * x if type(x) is int else norm((k * x[0], k * x[1]))


def ge(x, m):
    """x >= m at e = 0; the range is cut to the e with the same answer."""
    if type(x) is int:
        return x >= m
    v = x[0] - m
    a = x[1]
    if v >= 0:
        if a > 0:
            b = -(v // a)
            K.lo = b if K.lo is None or b > K.lo else K.lo
        else:
            b = v // -a
            K.hi = b if K.hi is None or b < K.hi else K.hi
        return True
    w = -1 - v
    if a > 0:
        b = w // a
        K.hi = b if K.hi is None or b < K.hi else K.hi
    else:
        b = -(w // -a)
        K.lo = b if K.lo is None or b > K.lo else K.lo
    return False


def eq(x, m):
    return x == m if type(x) is int else (not ge(x, m + 1) and ge(x, m))


def dm(x, d):
    if type(x) is int:
        return divmod(x, d)
    q, r = divmod(x[0], d)
    g = x[1]
    # need a*e divisible by d : e multiple of d/gcd ; quotient coefficient must be integer -> rescale demanded
    if g % d == 0:
        return norm((q, g // d)), r
    raise Frac(d // gcd(g, d))


class Frac(Exception):
    pass


def cross(q, right, w):
    w = list(w)
    p = 0 if right else len(w) - 1
    while 0 <= p < len(w):
        t = T[q][int(w[p])]
        if t[0] == "-":
            return None
        w[p] = t[0]
        p += 1 if t[1] == "R" else -1
        q = ord(t[2]) - 65
    return (1 if p > 0 else 0, q, "".join(w))


PS = [[[cross(q, r, w) for w in W] for r in (0, 1)] for q in range(6)]


def pushL(s, w, n):
    if not ge(n, 1):
        return
    if w == 0:
        if not s:
            return
        if s[-1][0] == 1:
            dec(s)
            pushL(s, 2, 1)
            pushL(s, 0, add(n, -1))
            return
    if s and s[-1][0] == w:
        s[-1] = (w, add(s[-1][1], n))
    else:
        s.append((w, n))


def pushR(s, w, n):
    if not ge(n, 1) or (w == 0 and not s):
        return
    if w == 1:
        if not s:
            s.append((0, 1))
        if s[-1][0] == 0:
            dec(s)
            pushR(s, 2, 1)
            pushR(s, 1, add(n, -1))
            return
    if s and s[-1][0] == w:
        s[-1] = (w, add(s[-1][1], n))
    else:
        s.append((w, n))


def dec(s):
    w, n = s[-1]
    if eq(n, 1):
        s.pop()
    else:
        s[-1] = (w, add(n, -1))


class Halt(Exception):
    pass


class Forever(Exception):
    pass


class Sim:
    def __init__(s, L, R, q=3):
        s.L = L
        s.R = R
        s.q = q
        s.right = 1
        s.mv = 0
        s.turns = []

    def word(s, left, w, n):
        S = s.L if left else s.R
        put = pushL if left else pushR
        if len(set(w)) == 1:
            put(S, int(w[0]), mul(len(w), n))
            return
        h = len(w) // 2
        if len(w) % 2 == 0 and w[:h] == w[h:]:
            s.word(left, w[:h], mul(2, n))
            return
        if w == "10":
            put(S, 2, n)
            return
        if w == "01":
            put(S, 0 if left else 1, 1)
            put(S, 2, add(n, -1))
            put(S, 1 if left else 0, 1)
            return
        assert type(n) is int and n < 8, (w, n)
        for _ in range(n):
            s.cells(left, w)

    def cells(s, left, w):
        if left:
            for c in w:
                pushL(s.L, int(c), 1)
        else:
            for c in reversed(w):
                pushR(s.R, int(c), 1)

    def move(s):
        S = s.R if s.right else s.L
        r = s.right
        blank = not S
        w, n = (0, 1) if blank else S[-1]
        a = PS[s.q][r][w]
        if a is None:
            raise Halt
        s.mv += 1
        if a[0] == r:
            if not blank and a[1] == s.q:
                S.pop()
                s.word(r, a[2], n)
                return
            b = PS[a[1]][r][w]
            if not blank and b and b[0] == r and b[1] == s.q and ge(n, 2):
                h, o = dm(n, 2)
                if o:
                    S[-1] = (w, 1)
                else:
                    S.pop()
                s.word(r, a[2] + b[2] if r else b[2] + a[2], h)
                return
            if not blank:
                dec(S)
            s.word(r, a[2], 1)
        else:
            if not blank:
                dec(S)
            s.cells(not r, a[2])
        s.q = a[1]
        s.right = a[0]

    def turn(s):
        while 1:
            was = s.right
            s.move()
            if not was and s.right:
                break
        t = (s.q, tuple(s.L), tuple(s.R), s.mv)
        H = s.turns
        H.insert(0, t)
        del H[10:]
        for p in range(1, 5):
            if 2 * p >= len(H):
                break
            a, b, c = H[0], H[p], H[2 * p]
            if not (a[0] == b[0] == c[0]) or a[3] - b[3] != b[3] - c[3]:
                continue
            if not (len(a[1]) == len(b[1]) == len(c[1]) and len(a[2]) == len(b[2]) == len(c[2])):
                continue
            ok = True
            mg = a[3] - b[3] + 4
            ks = []
            ds = [[], []]
            for side in (1, 2):
                for x, y, z in zip(a[side], b[side], c[side]):
                    if not (x[0] == y[0] == z[0]):
                        ok = False
                        break
                    d = add(x[1], mul(-1, y[1]))
                    d2 = add(y[1], mul(-1, z[1]))
                    if type(d) is tuple or d != d2:
                        ok = False
                        break
                    if d and not ge(z[1], mg):
                        ok = False
                        break
                    if d and x[0] != 2 and (d % 2 or not ge(x[1], 4) or not ge(z[1], 4)):
                        ok = False
                        break
                    ds[side - 1].append(d)
                    if d < 0:
                        ks.append((x[1], -d))
                if not ok:
                    break
            if not ok:
                continue
            if not ks:
                raise Forever
            best = None
            for x, d in ks:
                q = dm(add(x, -mg), d)[0]
                if best is None or not ge(add(q, mul(-1, best)), 0):
                    best = q
            if not ge(best, 1):
                continue
            s.L = [
                (w, add(n, mul(d, best)) if type(best) is int else add(n, mul(d, best)))
                for (w, n), d in zip(s.L, ds[0])
            ]
            s.R = [(w, add(n, mul(d, best))) for (w, n), d in zip(s.R, ds[1])]
            s.turns = []
            return

    def single(s):  # a^p D> 0 a^11
        return (
            s.q == 3
            and s.right
            and len(s.L) == 1
            and s.L[0][0] == 2
            and len(s.R) == 2
            and s.R[1] == (0, 1)
            and s.R[0] == (2, 11)
        )


def rounds(p0, a, maxev):
    """run from p=p0+a e; list of (p) at events"""
    s = Sim([(2, (p0, a) if a else p0)], [(2, 11), (0, 1)])
    n = 0
    while 1:
        s.turn()
        if s.single():
            yield s.L[0][1]
            n += 1
            if n >= maxev:
                return


def go(p, N, every):
    """N times: follow p + e for up to 12 rounds and jump over all rounds that repeat, or take the last p."""
    ev = 0
    t0 = time.time()
    log = []
    a = 1
    stats = [0, 0]
    while ev < N:
        q = p
        done = False
        A = 1
        while not done:
            K.reset()
            try:
                g = rounds(p, A, 12)
                done = True
                best = None
                for i, x in enumerate(g):
                    q = x
                    if type(x) is int:
                        break
                    d = x[0] - p
                    if x[1] != A:
                        break  # slope changed: just take the plain value
                    if d and d % A == 0:
                        k = (
                            (K.hi // (d // A))
                            if d > 0 and K.hi is not None
                            else (K.lo // (d // A)) if d < 0 and K.lo is not None else -1
                        )
                        if k == -1:
                            print("FOREVER? p", p, "d", d)
                            return
                        if k >= 1:
                            best = (k, d, i + 1)
                            break
            except Frac as f:
                A *= f.args[0]
                done = False
        x = q
        if best:
            k, d, i = best
            newp = p + (k + 1) * d
            stats[0] += 1
        else:
            newp = x if type(x) is int else x[0]
            k = 0
            stats[1] += 1
        ev += 1
        if ev % every == 0:
            print(
                ev,
                "p",
                newp if newp < 10**15 else "2^%.1f" % lg(newp),
                "A",
                A,
                (
                    ("jump %s x %s" % (best[0] if best[0] < 10**9 else "2^%.1f" % lg(best[0]), best[1]))
                    if best
                    else "plain"
                ),
                "t%.1f" % (time.time() - t0),
                flush=True,
            )
        p = newp
    return p


def lg(x):
    import math

    b = x.bit_length()
    return math.log2(x) if b < 900 else b - 60 + math.log2(x >> (b - 60))


if __name__ == "__main__":
    try:
        go(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
    except (Halt, Forever) as e:
        print(type(e).__name__)
