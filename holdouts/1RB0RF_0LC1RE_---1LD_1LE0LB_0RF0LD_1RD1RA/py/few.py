#!/usr/bin/env python3
"""Which starts A(a) of the stack map stop?  Checks the turns of lean/Few.lean and counts the stopping a.

  bound   the turns against the machine table (small a); starts with 2a + 5 < 2^m that stop within R + 1 rounds against
          (7 (m + R) + 1)^(R + 1); no two of them have the same history
  sizes   for a in [2^j, 2^(j+1)), each start followed until the size is 2^30 times larger: how many meet a halt, and how many a block
          too small for the proved rules
  growth  bits gained per round from random large starts

A state is ("A", a), ("S", a, blocks) or ("F", f, t, blocks), with f words 01 and t words 0111 behind the sweep.  Blocks are kept in reverse
order, so that the first block is the last entry.
"""
import random
import sys

T = {}
for q, row in zip("ABCDEF", "1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA".split("_")):
    for s in (0, 1):
        w = row[3 * s:3 * s + 3]
        T[q, s] = None if w[0] == "-" else (int(w[0]), 1 if w[1] == "R" else -1, w[2])


def turn(x):
    """(kind, next state); None as the next state is a stop."""
    if x[0] == "A":
        a = x[1]
        if a in (0, 2):
            return a, None
        return (1, ("A", (3 * a + 5) // 2)) if a % 2 else (3, ("S", a // 2 - 1, [a // 2]))
    if x[0] == "S":
        a, cs = x[1], x[2]
        if a < 4:
            return a, None
        if a % 2:
            return 4, ("S", (a - 3) // 2, cs[:-1] + [cs[-1] + 2, (a - 1) // 2])
        return 4, ("F", 3, (a - 4) // 2 + 1, cs)
    f, t, cs = x[1:]
    c = cs[-1]
    if c < 4 or c == 5:
        return min(c, 4), None
    n = (c - 7) // 2 if c % 2 else (c - 4) // 2
    if c % 2:
        if len(cs) == 1:
            return 6, ("A", 3 * (n + 4 + t) + f + 2)
        return 6, ("S", n + f + t + 3, cs[:-2] + [cs[-2] + n + t + 4])
    if len(cs) == 1:
        return 5, ("S", n + f + t + 2, [n + t + 2])
    if len(cs) == 2:
        return 5, ("A", cs[0] + 3 * (n + 1 + t) + f + 6)
    return 5, ("F", f + cs[-2] + 3, t + n + 1, cs[:-2])


def pushes(x):
    return x[0] == "S" and x[1] >= 5 and x[1] % 2 == 1


def halts(x):
    return x == ("A", 0) or (x[0] == "S" and x[1] == 1)


def size(x):
    if x[0] == "A":
        return 2 * x[1] + 5
    return 2 * x[1] + 2 * sum(x[2]) + 5 if x[0] == "S" else 2 * x[1] + 6 * x[2] + 3 * sum(x[3]) + 5


def history(a, rounds, top):
    """The history up to the stop and the last state, or (None, last state) if there is none in time."""
    x, hist, run = ("A", a), [], 0
    while len(hist) < rounds and size(x) < top:
        k, y = turn(x)
        if y is None:
            return tuple(hist + [(run, k)]), x
        if pushes(x):
            run += 1
        else:
            hist.append((run, k))
            run = 0
        x = y
    return None, x


def tape(x):
    """A or S as a word from the head on; the rest is blank."""
    if x[0] == "A":
        return [0] + [1, 0] * x[1] + [1]
    w = [0] + [1, 0] * x[1] + [1, 1, 0]
    for c in reversed(x[2]):
        w += [0] + [1, 0] * c
    return w + [1]


def machine(w, steps, want=()):
    """Run from the word w in state E: the number of words of want met in this order, and whether the machine halts."""
    t, p, q, seen = {i: b for i, b in enumerate(w)}, 0, "E", 0
    want = [[i for i, b in enumerate(v) if b] for v in want]
    for _ in range(steps):
        if want and q == "E" and t.get(p, 0) == 0:
            on = sorted(i for i, b in t.items() if b)
            if on and [i - p for i in on] == want[0]:
                want.pop(0)
                seen += 1
                if not want:
                    return seen, False
        a = T[q, t.get(p, 0)]
        if a is None:
            return seen, True
        t[p], q = a[0], a[2]
        p += a[1]
    return seen, False


def compare(top=50):
    met = 0
    for a in range(3, top):
        x, want = ("A", a), []
        while len(want) < 5:
            x = turn(x)[1]
            if x is None:
                break
            if x[0] != "F":
                want.append(tape(x))
        if want:
            assert machine(tape(("A", a)), 3000000, want)[0] == len(want), a
            met += len(want)
    print(f"the machine passes all {met} states A and S that the turns give from A(a), 3 <= a < {top}, up to 5 each")


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    if what == "sizes":
        halt, small = [], []
        for j in range(2, 15):
            ends = [history(a, 10 ** 9, a << 30) for a in range(2 ** j, 2 ** (j + 1))]
            ends = [x for h, x in ends if h is not None]
            halt.append(sum(map(halts, ends)))
            small.append(len(ends) - halt[-1])
        print("halts:", halt)
        print("small blocks:", small)
    elif what == "growth":
        random.seed(1)
        for m in (100, 1000):
            gain = [size(history(random.getrandbits(m) | 1 << m, 100, 2 ** (9 * m))[1]).bit_length() - m - 2 for _ in range(200)]
            print(f"{m} bits, 100 rounds: {sum(gain) / 200:.1f} bits gained on average")
    else:
        compare()
        for m in (6, 10, 13, 16):
            for R in (0, 1, 3, 9):
                h = [x for a in range((2 ** m - 4) // 2) if (x := history(a, R + 1, 2 ** 99)[0]) is not None]
                assert len(h) == len(set(h)) < (7 * (m + R) + 1) ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} stopping, bound {(7 * (m + R) + 1) ** (R + 1)}")


if __name__ == "__main__":
    main()
