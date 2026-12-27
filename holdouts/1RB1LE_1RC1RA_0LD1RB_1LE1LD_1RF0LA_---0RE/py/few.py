#!/usr/bin/env python3
"""Close calls and halts from the starts q c 0 t of five machines that share the walk of tools/lean/TM/HalvingWalk.lean.

  walk    the walk with each machine's numbers `par` (lean/Few.lean) against its phase map (tools/sweep/maps, from lean/Phases.lean)
  bound   starts (0, t) with t + a < 2^m that come to a close call within R + 1 rounds against (10 (m + 2 R) + 1)^(R + 1); no two of
          them have the same history
  late    of the starts (0, t) with t < 2^12, how many halt within 10, 100 and 1,000 phases
  growth  bits gained by 2 m + t and doublings made in 200 rounds from random starts of 2,000 bits

A round is a row of doublings and the turn after it.  A close call is t = 0 or -1 <= t - 2 m <= 5.
"""
import importlib
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/sweep"))
from maps._common import Stuck  # noqa: E402

# a, b, z, then mark, u, v, w for odd and for even t; last the second number of the phase `q` (or "s" for the mark)
PAR = {
    "1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE": (4, 6, 0, (0, 2, 6, 0), (0, 2, 8, 0), 0),
    "1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE": (4, 6, 0, (0, 1, 4, 0), (0, 1, 6, 0), 0),
    "1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE": (4, 6, 0, (0, 2, 6, 0), (0, 2, 8, 0), 0),
    "1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE": (4, 6, 1, (1, 2, 4, 2), (1, 2, 6, 2), "s"),
    "1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD": (3, 4, 0, (0, 2, 8, 0), (0, 2, 6, 0), 2),
}


def phase(tm):
    return importlib.import_module("maps.m_" + tm.replace("---", "ZZZ")).step


def turn(p, s, m, t):
    """`turn` of TM/HalvingWalk.lean; None for a close call."""
    a, b, z, odd, even, _ = p
    if 2 * m + 6 <= t:
        return 0, 2 * m + a + z * s, t - 2 * m - b
    if t == 0 or 2 * m <= t + 1:
        return None
    r, u, v, w = odd if t % 2 else even
    n = (t - 1) // 2
    return r, m - n - u, 4 * n + v + w * s


def kind(m, t):
    return 0 if t == 0 else 1 + min(t + 1 - 2 * m, 6) if 2 * m <= t + 1 else 8 + t % 2


def history(p, c, t, rounds):
    """(history up to the close call or None, last state, doublings)."""
    s, h, n = (0, c, t), [], 0
    while len(h) < rounds:
        r = 0
        while 2 * s[1] + 6 <= s[2]:
            s, r = turn(p, *s), r + 1
        h.append((r, kind(*s[1:])))
        n += r
        x = turn(p, *s)
        if x is None:
            return tuple(h), s, n
        s = x
    return None, s, n


def check_walk(tm, p):
    step = phase(tm)
    tag = "q"

    def enc(s, m, t):
        return (tag, m, s if p[5] == "s" else p[5], t)

    seen = 0
    for s in range(2 if p[5] == "s" else 1):
        for m in range(40):
            for t in range(120):
                y = turn(p, s, m, t)
                if y is None:
                    continue
                x = enc(s, m, t)
                for _ in range(4):
                    x = step(x)[0]
                    if x == enc(*y):
                        break
                else:
                    raise AssertionError((tm, s, m, t))
                seen += 1
    return seen


def halts(tm, p, t, phases):
    """The number of phases up to the halt, or None (also where the phase map is not defined, which happens only from t = 0)."""
    x, step = ("q", 0, 2 if p[5] == 2 else 0, t), phase(tm)
    for n in range(phases):
        try:
            x = step(x)[0]
        except Stuck:
            return None
        if x is None:
            return n + 1
    return None


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    for tm, p in PAR.items():
        print(tm)
        if what == "walk":
            print("  the walk agrees with the phase map at", check_walk(tm, p), "states")
        elif what == "late":
            n = [x for t in range(2 ** 12) if (x := halts(tm, p, t, 1000)) is not None]
            print("  halts:", [sum(x <= 10 ** i for x in n) for i in (1, 2, 3)])
        elif what == "growth":
            random.seed(1)
            bits = dbl = close = 0
            for _ in range(200):
                h, s, n = history(p, 0, random.getrandbits(2000) | 1 << 2000, 200)
                close += h is not None
                bits += (2 * s[1] + s[2]).bit_length() - 2001
                dbl += n
            print(f"  2,001 bits, 200 rounds: {bits / 200:.1f} bits gained, {dbl / 200:.0f} doublings on average, {close} close calls")
        else:
            for m in (8, 12, 16):
                for R in (0, 2, 9, 39):
                    h = [x for t in range(2 ** m - p[0]) if (x := history(p, 0, t, R + 1)[0]) is not None]
                    assert len(h) == len(set(h)) < (10 * (m + 2 * R) + 1) ** (R + 1)
                    print(f"  m = {m}, R = {R}: {len(h)} close calls, bound {(10 * (m + 2 * R) + 1) ** (R + 1):.3g}")


if __name__ == "__main__":
    main()
