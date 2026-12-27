#!/usr/bin/env python3
"""Few starts lead to a halt: the counts behind lean/Few.lean.

A state is a zigzag start (t, a, j, r), t = 'y' or 'Y', a >= 3, r >= 2, j even, and j = 0 unless t = 'y' and a = 5.
A turn is one pass of the closed pass map (lean/Close.lean).

  bound   compares the turn with the plain frame map of lean/Phases.lean, and counts, for some r, the starts
          y(a, 0, r), 3 <= a < 3 + 2^12, that halt within R + 1 turns, against 9^(R + 1)
  pairs   all comparable pairs of small states: the same kind of turn keeps them comparable, and not both halt
  late    how many of the 4,096 starts y(a, 0, 5) halt within 10, 100, 1,000 and 10,000 turns
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def turn(s):
    """(kind, next state); the next state is None at a halt."""
    c, a, j, r = s
    q, m = divmod(a, 3)
    d = r - q
    t = 4 * q + 2 * j
    if d < 0:
        return 2, (c, a + 1 - 3 * r, 0, 4 * r + 2 * j + 2)
    if c == "y":
        if m == 0:
            if d >= 3:
                return 3, ("y", t + 2, 0, d - 1)
            return [(6, ("y", 7, 0, t - 2)), (6, ("y", 3, 0, t + 3)), (3, ("y", t + 3, 0, 2))][d]
        if m == 1:
            if d >= 6:
                return 0, ("y", t + 7, 0, d - 4)
            return [(4, ("y", 5, 2, t)), (6, ("y", 3, 0, t + 5)), (7, None), (7, ("y", t + 3, 0, 6)),
                    (6, ("y", t + 5, 0, 4)), (7, ("y", t + 5, 0, 6))][d]
        if d >= 3:
            return 1, ("Y", t + 2, 0, d - 1)
        return [(2, ("y", 3, 0, t + 2)), (4, ("y", 5, 2, t + 3)), (5, ("Y", t + 3, 0, 2))][d]
    if m == 0:
        if d >= 3:
            return 3, ("y", t + 5, 0, d - 1)
        return [(6, ("y", 11, 0, t - 3)), (6, ("y", 7, 0, t + 2)), (3, ("y", t + 6, 0, 2))][d]
    if m == 1:
        if d >= 7:
            return 0, ("y", t + 11, 0, d - 5)
        return [(4, ("y", 5, 2, t + 1)), (6, ("y", 7, 0, t + 4)), (4, ("y", 3, 0, t + 9)), (5, None),
                (6, ("y", t + 7, 0, 6)), (7, ("y", t + 9, 0, 4)), (5, ("y", t + 9, 0, 6))][d]
    if d >= 3:
        return 1, ("y", 5, 2 * q + 2, d - 1)
    return [(2, ("Y", 3, 0, t + 2)), (4, ("y", 5, 0, t + 5)), (5, ("y", 3, 0, t + 10))][d]


def good(s):
    c, a, j, r = s
    return a >= 3 and r >= 2 and j % 2 == 0 and (j == 0 or (c == "y" and a == 5))


def frame_map():
    """The plain frame map, read from the table `next` in lean/Phases.lean."""
    rows = {}
    text = open(os.path.join(HERE, "..", "lean", "Phases.lean")).read()
    text = text[text.index("def next"):]
    for line in text.split("\n")[1:]:
        m = re.match(r"  \| \.(\w) (.*?) => (.*)", line)
        if not m:
            if rows and not line.strip():
                break
            continue
        conds, names = [], {}
        for i, p in enumerate(re.findall(r"\(\w \+ \d+\)|\w", m[2])):
            v = f"s[{i + 1}]"
            if p.isdigit():
                conds.append(f"{v} == {p}")
            elif p[0] == "(":
                n, k = re.match(r"\((\w) \+ (\d+)\)", p).groups()
                conds.append(f"{v} >= {k}")
                names[n] = f"({v} - {k})"
            else:
                names[p] = v
        res = "None"
        if m[3].strip() != "none":
            x = re.match(r"some \(\.(\w) \((.*?)\) \((.*?)\) \((.*?)\)\)", m[3]).groups()
            nums = [re.sub(r"\b[ljr]\b", lambda w: names[w[0]], e) for e in x[1:]]
            res = f"('{x[0]}', {nums[0]}, {nums[1]}, {nums[2]})"
        rows.setdefault(m[1], []).append(eval(f"lambda s: ({' and '.join(conds) or 'True'}, {res})"))

    def step(s):
        for f in rows[s[0]]:
            ok, t = f(s)
            if ok:
                return t
        raise ValueError(s)
    return step


def halt_turn(s, most):
    for k in range(1, most + 1):
        s = turn(s)[1]
        if s is None:
            return k
    return None


def small(n):
    return [(c, a, j, r) for c in "yY" for a in range(3, n) for j in (range(0, 24, 2) if (c, a) == ("y", 5) else (0,))
            for r in range(2, n - 8)]


def below(s, t):
    return s[0] == t[0] and s != t and s[1] <= t[1] and s[2] <= t[2] and s[3] >= t[3]


def bound():
    step, n = frame_map(), 0
    for s in small(40):
        want, x = turn(s)[1], step(s)
        while x is not None and x != want:
            x = step(x)
        assert x == want and (want is None or good(want)), s
        n += 1
    print(f"{n} turns agree with the plain frame map")
    for r in (2, 5, 40, 1000):
        t = [halt_turn(("y", a, 0, r), 6) for a in range(3, 3 + 2**12)]
        row = [sum(1 for k in t if k is not None and k <= R + 1) for R in range(6)]
        assert all(c < 9**(R + 1) for R, c in enumerate(row))
        print(f"r = {r}: halts within 1..6 turns", row)


def pairs():
    states, n = small(40), 0
    for s in states:
        k, u = turn(s)
        for t in states:
            if below(s, t):
                k2, v = turn(t)
                if k == k2:
                    n += 1
                    assert not (u is None and v is None), (s, t)
                    assert u is None or v is None or below(u, v) or below(v, u), (s, t)
    print(f"{n} comparable pairs with the same kind of turn: all stay comparable, none halts twice")


def late():
    t = [halt_turn(("y", a, 0, 5), 10000) for a in range(3, 3 + 2**12)]
    print("halts of 4,096 starts within 10, 100, 1,000, 10,000 turns:",
          [sum(1 for k in t if k is not None and k <= m) for m in (10, 100, 1000, 10000)])


if __name__ == "__main__":
    {"bound": bound, "pairs": pairs, "late": late}[sys.argv[1] if len(sys.argv) > 1 else "bound"]()
