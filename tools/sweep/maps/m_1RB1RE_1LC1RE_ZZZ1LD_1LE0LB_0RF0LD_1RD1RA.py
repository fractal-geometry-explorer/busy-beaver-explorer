"""1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: lean/Map.lean `next` (nextA ... nextT), `drainN`, `halts_iff`.

The phases of a round, as flat tuples (a = 01, b = 0111, M = 0110101; lists left of the head nearest-first):

  ("A", x0, ..., xk)                    A [x0..xk]      E> 0 1 a^x0 110 a^x1 ... 110 a^xk
  ("S", ns, p1, g1, ..., pn, gn, y...)  S segs rest     segs M D> a^y0 110 a^y1 ...
  ("B", ns, pairs..., y...)             B segs rest     segs M 011 B> a^y0 110 ...
  ("F", ns, pairs..., nT, T..., y...)   F segs T rest   segs (blocks T) 0 F> a^y0 110 ...
  ("R", ns, pairs..., r...)             R segs Rb       segs (blocks Rb) D>, blank right
  ("T", nL, l..., s...)                 T Lb Rr         (blocks Lb) E> 1 1 a^s0 110 a^s1 ...

segs = ((p1, g1), ..., (pn, gn)), nearest the blocks first: (p, g) is b^g and beyond it the patch P_p.  The Lean
`next` sends the shapes its rules do not cover to a raw machine configuration and steps it one machine step at a
time; this module stops there with `Stuck` instead.  `drainN` is the closed form of g drain trips (MapTrip.lean).
"""
from maps._common import Stuck

MACHINE = "1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
LEAN = "holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/Map.lean: next, halts_iff"
VARS = ("tag", "phase lists")
START = ("A", 7)
HALT = "A [1, z, ...] with z >= 1, or A [1, 0, w, ...] with w >= 1 (halt1S, halt1D)"
KIND = "phase"
BOUND = "fitted phase model (not proved) 300,000 rounds"

PRE = {1: (3, 2), 2: (3, 4, 3), 3: (3, 3, 3)}


def sub(s, j, k):
    """s[j:k], one item at a time (the compiler takes only constant slice bounds)."""
    out = ()
    for i in range(j, k):
        out = out + (s[i],)
    return out


def raw(why):
    raise Stuck("the Lean map continues raw: " + why)


def add_last(d, l):
    n = len(l)
    return sub(l, 0, n - 1) + (l[n - 1] + d,)


def drain_n(g, l):
    if len(l) == 1:
        return (l[0] + 3 * g,)
    return (l[0] + 2 * g,) + add_last(g, sub(l, 1, len(l)))


def valid(l):
    i = 0
    n = len(l)
    while i < n:
        if l[i] >= 2:
            i += 1
        elif l[i] == 1 and i + 1 < n and l[i + 1] >= 2:
            i += 2
        else:
            return False
    return True


def step(s):
    t = s[0]
    if t == "A":
        bl = sub(s, 1, len(s))
        if len(bl) == 0:
            raw("A []")
        x = bl[0]
        if len(bl) == 1:
            if x % 2 == 1 and x >= 5:
                return ("R", 1, 0, x // 2 + 1, 1), "A0o"
            if x % 2 == 0 and x >= 4:
                return ("R", 1, 0, x // 2 - 1, 1, 1, 2), "A0e"
            raw("A [%d]" % x)
        z = bl[1]
        if x == 1:
            if z >= 1:
                return None, "H1S"
            if len(bl) >= 3 and bl[2] >= 1:
                return None, "H1D"
            raw("A [1, 0, 0, ...]")
        if x % 2 == 1:
            return ("S", 1, 0, x // 2) + sub(bl, 1, len(bl)), "A1o"
        if x == 0:
            raw("A [0, ...]")
        return ("F", 1, 0, x // 2 - 1, 1, 4) + sub(bl, 1, len(bl)), "A1e"
    if t == "S":
        ns = s[1]
        e = 2 + 2 * ns
        rest = sub(s, e, len(s))
        if ns >= 1 and s[3] >= 1 and len(rest) >= 1:
            p = s[2]
            g = s[3] - 1
            far = sub(s, 4, e)
            x = rest[0]
            if len(rest) == 1:
                if x % 2 == 0 and x >= 4:
                    return ("R", ns + 1, 1, x // 2, p, g) + far + (1,), "Le"
                if x % 2 == 1 and x >= 5:
                    return ("R", ns + 1, 1, x // 2 - 1, p, g) + far + (1, 1, 2), "Lo"
                raw("S last block %d" % x)
            more = sub(rest, 1, len(rest))
            if x % 2 == 0 and x >= 4:
                return ("S", ns + 1, 1, x // 2 - 1, p, g) + far + more, "Pe"
            if x == 2:
                return ("S", ns + 1, 1, 0, p, g) + far + more, "P2"
            if x == 0:
                return ("B",) + sub(s, 1, e) + more, "P0"
            if x % 2 == 1 and x >= 5:
                return ("F", ns + 1, 1, x // 2 - 1, p, g) + far + (1, 4) + more, "Po"
            if x == 3:
                return ("F", ns, p, g) + far + (2, 7, 2) + more, "P3"
            raw("S block 1")
        if ns >= 2 and s[2] == 1 and s[3] == 0 and s[5] >= 1 and len(rest) >= 2:
            p = s[4]
            g = s[5] - 1
            far = sub(s, 6, e)
            x = rest[0]
            more = sub(rest, 1, len(rest))
            if x % 2 == 0 and x >= 6:
                return ("S", ns, 2, x // 2 - 1, p, g) + far + more, "Ne"
            if x % 2 == 1 and x >= 7:
                return ("F", ns, 2, x // 2 - 1, p, g) + far + (1, 4) + more, "No"
            raw("S borrow block %d" % x)
        raw("S shape")
    if t == "B":
        ns = s[1]
        e = 2 + 2 * ns
        rest = sub(s, e, len(s))
        if ns >= 1 and s[3] >= 2 and len(rest) >= 1:
            p = s[2]
            g = s[3] - 2
            far = sub(s, 4, e)
            x = rest[0]
            if len(rest) == 1:
                if x % 2 == 0 and x >= 6:
                    return ("R", ns + 1, 3, x // 2 - 2, p, g) + far + (1, 1, 2), "BLe"
                if x % 2 == 1 and x >= 7:
                    return ("R", ns + 1, 3, x // 2, p, g) + far + (1,), "BLo"
                raw("B last block %d" % x)
            more = sub(rest, 1, len(rest))
            if x % 2 == 0 and x >= 6:
                return ("F", ns + 1, 3, x // 2 - 2, p, g) + far + (1, 4) + more, "Be"
            if x % 2 == 1 and x >= 7:
                return ("S", ns + 1, 3, x // 2 - 1, p, g) + far + more, "Bo"
            raw("B block %d" % x)
        raw("B shape")
    if t == "F":
        ns = s[1]
        e = 2 + 2 * ns
        nT = s[e]
        T = sub(s, e + 1, e + 1 + nT)
        rest = sub(s, e + 1 + nT, len(s))
        if nT >= 1 and len(rest) >= 1:
            x = rest[0]
            t0 = T[0]
            Tf = sub(T, 1, nT)
            if len(rest) == 1:
                return ("R",) + sub(s, 1, e) + (x + t0 + 1,) + Tf, "FL"
            return ("F",) + sub(s, 1, e) + (nT + 1, 0, x + t0 + 1) + Tf + sub(rest, 1, len(rest)), "Fx"
        raw("F shape")
    if t == "R":
        ns = s[1]
        e = 2 + 2 * ns
        Rb = sub(s, e, len(s))
        if ns >= 1 and s[3] >= 1 and len(Rb) >= 1 and Rb[0] >= 1:
            p = s[2]
            g = s[3]
            rs = sub(Rb, 1, len(Rb))
            if ns == 1 and p == 0:
                if valid(rs):
                    return ("R", 0) + drain_n(g, Rb), "D0"
                raw("R blocks")
            if valid(rs) and 1 <= p and p <= 3:
                pre = PRE[p]
                D = add_last(pre[0], drain_n(g, Rb)) + sub(pre, 1, len(pre))
                return ("R", ns - 1) + sub(s, 4, e) + D, "D%d" % p
            raw("R group")
        blank_left = ns == 0 or (ns == 1 and s[2] == 0 and s[3] == 0)
        if blank_left and len(Rb) >= 1 and Rb[0] >= 1:
            if len(Rb) == 1:
                return ("A", Rb[0]), "Rzs"
            return ("T", len(Rb) - 1) + sub(Rb, 1, len(Rb)) + (Rb[0],), "Rz"
        raw("R shape")
    if t == "T":
        nL = s[1]
        Lb = sub(s, 2, 2 + nL)
        Rr = sub(s, 2 + nL, len(s))
        if nL >= 1 and len(Rr) >= 1:
            s0 = Rr[0]
            rs = sub(Rr, 1, len(Rr))
            l = Lb[0]
            if nL == 1:
                if l >= 2:
                    return ("A", l - 2, s0 + 1) + rs, "T0"
                raw("T last block %d" % l)
            l2 = Lb[1]
            if l == 1:
                if l2 >= 2:
                    if nL == 2:
                        return ("A", l2 - 2, 0, s0 + 1) + rs, "T01"
                    return ("T", nL - 2) + sub(Lb, 2, nL) + (l2 - 2, 0, s0 + 1) + rs, "Tm1"
                raw("T block 1 then %d" % l2)
            if l >= 2:
                return ("T", nL - 1) + sub(Lb, 1, nL) + (l - 2, s0 + 1) + rs, "Tm"
            raw("T block %d" % l)
        raw("T shape")
    raise Stuck("unknown tag")
