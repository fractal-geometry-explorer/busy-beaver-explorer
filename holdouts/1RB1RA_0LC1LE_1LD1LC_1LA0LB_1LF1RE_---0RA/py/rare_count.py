"""How often does the counter of a walk run out?  Counting, against `rare` in lean/Rare.lean, for the five open machines of this kind.

    python3 rare_count.py

For each machine: every start of a block of q^k numbers is followed for k rounds (`met`), the same share is computed from fair dice
(`dice`, exact), and both are compared with the proved bound x^f, f the height (counter, +1 or +2 where the halt is that far below 0).
"""
from fractions import Fraction

# name: q, p, added number by (height, remainder), step of the height by (height, remainder), proved factor, numbers from
WALKS = {
    "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA": (2, 3, lambda f, r: (2, 4)[r], lambda f, r: (-1, 2)[r], Fraction(34, 55), 1000),
    "1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA": (
        2, 3, lambda f, r: 2 if f == 1 or r == 0 else 6 if f == 2 else 5, lambda f, r: 2 if (r == 0) != (f == 1) else -1, Fraction(34, 55), 1000),
    "1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC": (3, 4, lambda f, r: (4, 4, 5)[r], lambda f, r: (-1, 1, 1)[r], Fraction(1, 2), 1000),
    "1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB": (3, 4, lambda f, r: (4, 7, 4)[r], lambda f, r: (6, -1, 4)[r], Fraction(67, 200), 1000),
    "1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---": (3, 4, lambda f, r: (1, 5, 8)[r], lambda f, r: (4, 6, -1)[r], Fraction(67, 200), 1000),
}


def met(w, k, f):
    q, p, A, s, _, N = w
    c = 0
    for n in range(N, N + q**k):
        h = f
        for _ in range(k):
            r = n % q
            n, h = p * (n // q) + A(h, r), h + s(h, r)
            if h == 0:
                c += 1
                break
    return c


def dice(w, k, f):
    """number of the q^k sequences of remainders that come down to 0"""
    q, s = w[0], w[3]
    level, out = {f: 1}, 0
    for i in range(k):
        new = {}
        for h, c in level.items():
            for r in range(q):
                g = h + s(h, r)
                if g == 0:
                    out += c * q ** (k - 1 - i)
                else:
                    new[g] = new.get(g, 0) + c
        level = new
    return out


for name, w in WALKS.items():
    q, x = w[0], w[4]
    k = 16 if q == 2 else 10
    print(name)
    for f in (1, 2, 3, 5, 8):
        m, d = met(w, k, f), dice(w, k, f)
        assert m == d and m <= x**f * q**k
        print(f"  height {f}: {m} of {q**k} starts = {m / q**k:.5f}; in 200 rounds {dice(w, 200, f) / q**200:.5f}; proved at most {float(x**f):.5f}")
