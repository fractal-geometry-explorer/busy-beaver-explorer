"""The state of the counter in a long climb of even entries is a function of the size of the entry: an exact check.

    python3 section.py

Setting (README, "Oversized entries").  In such a climb the entries are 3 s, then 4 s, then s is 8 times larger, and all are
even.  All sizes are taken without their lower-order terms, F(j) = phi^(j+4) / sqrt 5, with the parities of the true F(j).
Just before the entry 3 s is read the counter is at a level j with x = s/2 (the entry before) and a parity of x.

Claim: there is a function T from s in [1, phi^6) to (j, parity), constant on 16 intervals, extended by
T(phi^6 s) = T(s) + 6 levels, such that reading 3 s and 4 s from T(s) leads to T(8 s), for every s that is not an endpoint.
So a counter that is once in the state T(s) stays on T; T shifted by 3 levels (s -> phi^3 s) is the second solution.

The proof is a finite check in Q(sqrt 5), without rounding: on an interval between two neighbouring points of the set
"endpoints of T, endpoints divided by 8, and 2 F(j), F(j)/3, F(j)/4" every comparison made while reading is between functions a s + b, so if it holds
weakly at both ends and strictly at the middle, it holds inside.
"""
from fractions import Fraction as Q

ODD = [1, 1, 0]                                 # parity of F(j)


class R:
    """a + b sqrt 5"""
    def __init__(s, a, b=0):
        s.a, s.b = Q(a), Q(b)

    def __add__(s, o):
        return R(s.a + o.a, s.b + o.b)

    def __sub__(s, o):
        return R(s.a - o.a, s.b - o.b)

    def __mul__(s, o):
        return R(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)

    def sign(s):
        t = s.a * abs(s.a) + 5 * s.b * abs(s.b)
        return (t > 0) - (t < 0)


PHI, PSI = R(Q(1, 2), Q(1, 2)), R(Q(-1, 2), Q(1, 2))
ROOT = R(0, Q(1, 5))                            # 1 / sqrt 5


def power(n):
    r = R(1)
    for _ in range(abs(n)):
        r = r * (PHI if n > 0 else PSI)
    return r


POW = {n: power(n) for n in range(-40, 60)}


def F(j):
    return POW[j + 4] * ROOT


def less(u, v):
    return (u - v).sign() < 0


def base(s):
    """s = phi^(6 n) t with 1 <= t < phi^6: (t, n)"""
    n = 0
    while less(s, R(1)):
        s, n = s * POW[6], n - 1
    while not less(s, POW[6]):
        s, n = s * POW[-6], n + 1
    return s, n


def read(s, j, xp, ends):
    """Read 3 s and 4 s at level j, x = s/2.  Every comparison x > F(j) is decided at s and must hold weakly at the ends.
    Returns the new level and parity, and the levels at which an entry e is met at x = 0, as (factor, level)."""
    c, off, meets = Q(1, 2), R(0), []           # x = c s - off
    for f in (3, 4):
        ep = 0
        while True:
            while True:
                v = (R(c) * s - off - F(j)).sign()
                assert v and all((R(c) * t - off - F(j)).sign() in (0, v) for t in ends)
                if v < 0:
                    break
                off, xp, j = off + F(j), xp ^ ODD[j % 3] ^ 1, j + 1
            j += 1
            if xp == ODD[(j - 1) % 3]:
                c, off, xp = Q(f), R(0), ep ^ 1
                break
            meets.append((f, j))
            c, off, ep, xp = Q(0), R(0), ep ^ 1, 1
    return j, xp, meets


def section():
    """The endpoints of T with the value on the interval that starts there: [(s, j, parity)], sorted, 1 <= s < phi^6."""
    third = R(Q(1, 3))
    pts = []
    for i, n in ((-1, 8), (0, 5), (1, 2)):      # s = 8^k F(i) / 3
        s = F(i) * third
        for _ in range(n):
            s = base(s * R(8))[0]
            pts.append(s)
    pts.append(base(F(-7) * R(16))[0])
    pts.sort(key=lambda r: float(r.a) + float(r.b) * 5 ** .5)
    vals = [(-3, 1), (-1, 1), (-3, 1), (-2, 1), (-1, 1), (1, 0), (-1, 1), (1, 0), (2, 0), (1, 0), (2, 0), (1, 0), (2, 0),
            (4, 1), (2, 0), (4, 1)]
    return [(s, j, xp) for s, (j, xp) in zip(pts, vals)]


def at(sec, s):
    """T(s)"""
    t, n = base(s)
    j, xp = sec[-1][1] - 6, sec[-1][2]          # below the first endpoint: the last interval, one turn earlier
    for e, a, b in sec:
        if less(e, t):
            j, xp = a, b
    return j + 6 * n, xp


def check():
    sec = section()
    cuts = {}
    for e, _, _ in sec:
        for s in (e, base(e * R(Q(1, 8)))[0]):
            cuts[s.a, s.b] = s
    for j in range(6):                          # where x = s/2, 3 s or 4 s can pass a level
        for f in (2, Q(1, 3), Q(1, 4)):
            s = base(F(j) * R(f))[0]
            cuts[s.a, s.b] = s
    cuts = sorted(cuts.values(), key=lambda r: float(r.a) + float(r.b) * 5 ** .5)
    cuts.append(cuts[0] * POW[6])
    least, met = 99, set()
    for u, v in zip(cuts, cuts[1:]):
        assert less(u, v)
        mid = (u + v) * R(Q(1, 2))
        for shift in (0, 3):                    # T and the second solution
            j, xp = at(sec, mid * POW[-shift])
            j2, xp2, meets = read(mid, j + shift, xp, (u, v))
            a, b = at(sec, mid * R(8) * POW[-shift])
            assert (j2, xp2) == (a + shift, b), (j2, xp2, a, b)
            for f, l in meets:                  # the entry f s stays below the halting bound 2 F(l + 2) at both ends
                assert not less(R(2) * F(l + 2), R(f) * v)
                met.add(f)
    return len(sec), len(cuts) - 1


if __name__ == "__main__":
    n, m = check()
    print(f"T has {n} intervals; reading 3 s, 4 s leads from T(s) to T(8 s) on all {m} pieces, for T and its shift by 3 levels;"
          " no entry reaches the halting bound")
