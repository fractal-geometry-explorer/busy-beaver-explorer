#!/usr/bin/env python3
"""Which starting lengths N of X(0,0,N) = 1 D> 0 1^N lead to a halt?  Checks the turns of lean/Few.lean and counts halting N.

  bound    the turns against the counter map (nxt of lean/Model.lean); halting N below 2^m within R + 1 rounds against
           (17 (m + 3R) + 1)^(R + 1); no two of them have the same history
  sizes    halting N in [2^j, 2^(j+1)), each start followed until the size is 2^30 times larger
  rounds   rounds of the real run, by the size of its counters
"""
import sys


def nxt(s, a, b, c):
    """The counter map in real counts; None is the halt."""
    if s == "X":
        if a == 0 and b > 0:
            a, b = 1, b - 1
        if c == 1:
            if a >= 5:
                return "X", a - 5, 0, 2 * b + 9
            return ("X",) + {4: (4, 0, 2 * b + 7), 3: (4, 0, 2 * b + 5), 2: (0, 0, 2 * b + 9), 1: (1, 0, 2 * b + 5)}[a]
        return {0: ("Z", 3, 0, c - 1), 1: ("Y", 3, b, c - 1), 2: ("X", 2, b + 2, c - 1), 3: ("X", 1, b + 1, c - 1)}.get(a, ("X", a - 3, b + 2, c - 1))
    if s == "Y":
        if c == 1:
            return "X", a, 1, 2 * b + 3
        return ("Y", a + 3, b - 1, c - 1) if b else ("Z", a + 3, 0, c - 1)
    if c >= 6:
        return "X", a + 4, 0, c - 5
    return {1: ("X", a, 1, 1), 2: None, 3: ("X", a, 0, 5), 4: ("X", a + 2, 0, 3), 5: ("X", a + 2, 0, 5)}[c]


def doubles(a, b, c):
    return a % 3 == 1 and b == 0 and c >= a + 7


def after_y(b, d):
    """(kind, state) after Y(3, b, d)."""
    e, a = d - b - 1, 6 + 3 * b
    if e <= 0:
        return 0, (3 * d, 1, 2 * b + 5 - 2 * d)
    return max(1, min(e, 6) - 1), {1: (a, 1, 1), 2: None, 3: (a, 0, 5), 4: (a + 2, 0, 3), 5: (a + 2, 0, 5)}.get(e, (a + 4, 0, e - 5))


def turn(a, b, c):
    """(kind, next state)."""
    t = (a - 1) // 3
    if c <= t + 1:
        d, b = a - 3 * (c - 1), b + 2 * (c - 1)
        y = {4: (4, 0, 2 * b + 7), 3: (4, 0, 2 * b + 5), 1: (1, 0, 2 * b + 5)}.get(d, (7, 0, 2 * b + 3))
        return min((d - 1) // 3, 2), (d - 5, 0, 2 * b + 9) if d >= 6 else y
    if a % 3 == 2:
        return 3, (7, 0, 2 * (b + 2 * (c - 1)) + 3)
    if a % 3 == 1:
        k, y = after_y(b + 2 * t, c - t - 1)
        return 4 + k, y
    if c == t + 2:
        return 10, (1, 0, 2 * (b + 2 * t) + 7)
    k, y = after_y(b + 2 * t + 1, c - t - 2)
    return 11 + k, y


def compare(top=70):
    for a in range(1, top):
        for b in (0, 1):
            for c in range(1, 2 * top):
                y, s = turn(a, b, c)[1], ("X", a, b, c)
                while (s := nxt(*s)) is not None and s != ("X",) + (y or ()):
                    assert s[1] + s[2] + s[3] < 99 * top, (a, b, c)
                assert (y is None) == (s is None) == (a % 3 != 2 and c == a + b + 3)
                if doubles(a, b, c):
                    assert y == (2 * a + 8, 0, c - a - 6)
    print(f"turns agree with the counter map for a < {top}, b < 2, c < {2 * top}, and halt exactly at c = a + b + 3 with a % 3 != 2")


def history(N, rounds, top):
    """The history up to the halt, or None if there is none within the rounds or below the size top."""
    x, hist, run = (7, 0, N - 6), [], 0
    while len(hist) < rounds and x[0] + x[2] < top:
        k, y = turn(*x)
        if y is None:
            return tuple(hist + [(run, -1)])
        if doubles(*x):
            run += 1
        else:
            hist.append((run, k))
            run = 0
        x = y
    return None


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    if what == "sizes":
        print([sum(history(N, 10 ** 9, N << 30) is not None for N in range(max(7, 2 ** j), 2 ** (j + 1))) for j in range(2, 15)])
    elif what == "rounds":
        x, rounds, t = (2, 0, 3), 0, 1
        while t < 5:
            rounds += not doubles(*x)
            x = turn(*x)[1]
            if (x[0] + x[2]).bit_length() >= 1000 * t:
                print(f"{1000 * t} bits: {rounds} rounds")
                t += 1
    else:
        compare()
        for m in (6, 10, 13, 16):
            for R in (0, 1, 3, 9):
                h = [x for N in range(7, 2 ** m - 1) if (x := history(N, R + 1, 2 ** 99)) is not None]
                assert len(h) == len(set(h)) < (17 * (m + 3 * R) + 1) ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} halting, bound {(17 * (m + 3 * R) + 1) ** (R + 1)}")


if __name__ == "__main__":
    main()
