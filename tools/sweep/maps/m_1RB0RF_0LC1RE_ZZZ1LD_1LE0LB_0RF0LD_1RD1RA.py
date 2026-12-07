"""1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: lean/Orbit.lean `next`, `sweepF`, `halts_iff`.

States: ("A", a) is A(a) = 0^inf E> 0 (10)^a 1 0^inf; ("S", a, c1, ..., ck) is
S(a; c1..ck) = 0^inf E> 0 (10)^a 1 1 0 [0 (10)^c1] ... [0 (10)^ck] 1 0^inf.  The Lean `next` sends the small
shapes its rounds do not cover (a = 0 or 2 in S, an empty stack, a sweep block below 7 odd / 4 even) to a raw
machine configuration and steps it one machine step at a time; this module stops there with `Stuck` instead.
"""
from maps._common import Stuck

MACHINE = "1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
LEAN = "holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/Orbit.lean: next, sweepF, halts_iff"
VARS = ("tag", "a", "c1..ck")
START = ("A", 103)
HALT = "A(0), or S(1; c, ...) (halts_a0, halts_s1)"
KIND = "stack"
BOUND = "A(70796) at step 9.4e9 of the direct run (README); fitted map (not proved) 3e4 states"


def rest_from(s, j, out):
    """out + s[j:], one item at a time (the compiler takes only constant slice bounds)."""
    for idx in range(j, len(s)):
        out = out + (s[idx],)
    return out


def step(s):
    if s[0] == "A":
        a = s[1]
        if a == 0:
            return None, "H"
        if a % 2 == 1:
            return ("A", (3 * a + 5) // 2), "Ao"
        if a == 2:
            return ("S", 0, 1), "A2"
        return ("S", a // 2 - 1, a // 2), "Ae"
    a = s[1]
    if len(s) < 3:
        raise Stuck("S with an empty stack: the Lean map continues raw")
    c = s[2]
    if a == 1:
        return None, "H"
    if a == 3:
        return rest_from(s, 3, ("S", 0, 1, c + 2)), "P3"
    if a % 2 == 1:
        return rest_from(s, 3, ("S", (a - 3) // 2, (a - 1) // 2, c + 2)), "P"
    if a < 4:
        raise Stuck("S(%d; ...): the Lean map continues raw" % a)
    # the sweep (sweepF 3 ((a - 4) / 2 + 1) [c1, ..., ck])
    f = 3
    t = (a - 4) // 2 + 1
    i = 2
    while True:
        c = s[i]
        left = len(s) - i
        if c % 2 == 1:
            if c < 7:
                raise Stuck("sweep block %d < 7: the Lean map continues raw" % c)
            w = (c - 7) // 2
            if left == 1:
                return ("A", 3 * (w + 4 + t) + f + 2), "T1"
            return rest_from(s, i + 2, ("S", w + f + t + 3, s[i + 1] + w + t + 4)), "T2"
        if c < 4:
            raise Stuck("sweep block %d < 4: the Lean map continues raw" % c)
        n = (c - 4) // 2
        if left == 1:
            return ("S", n + f + t + 2, n + t + 2), "T3"
        if left == 2:
            return ("A", s[i + 1] + 3 * (n + 1 + t) + f + 6), "T4"
        f = f + s[i + 1] + 3
        t = t + n + 1
        i = i + 2
