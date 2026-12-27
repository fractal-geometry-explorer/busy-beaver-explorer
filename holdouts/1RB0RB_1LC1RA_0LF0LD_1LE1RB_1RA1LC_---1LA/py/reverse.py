"""The digit map of 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA backwards, and the fate of a round.

A word is (a, digits) with a row of 2s of any length understood at the right end (the map does not depend on its length,
lean/Reverse.lean next_tail).  next moves at the last digit 0, prev at the last odd digit; each undoes the other.  So a
round either comes back to its own start (the machine then never halts), or it can be followed back to a word with only
even digits and forward to a word without 0.

  python3 py/reverse.py        about 20 s
"""
import collections
import itertools
import random

from digit_map import G, step


def strip(d):
    d = list(d)
    while d and d[-1] == 2:
        d.pop()
    return tuple(d)


def nxt(w):
    """The next word, or None at the end of a round (no digit 0 left)."""
    a, d = w
    if 0 not in d:
        return None
    b, e = step(a, list(d))
    return b, strip(e)


def prv(w):
    """The word before, or None if every digit is even."""
    a, d = w
    i = len(d) - 1
    while i >= 0 and d[i] % 2 == 0:
        i -= 1
    if i < 0:
        return None
    y, zeros = [1] * (d[i] // 2), 0
    for x in list(d[i + 1:]) + [2]:
        if x == 0:
            zeros += 1
        else:
            y += [zeros + 2] + [1] * (x // 2 - 1)
            zeros = 0
    if i == 0:
        b, left = (2, [0]) if a == 1 else (1, [0]) if a == 2 else (a - 2, [0, 0])
    elif d[i - 1]:
        b, left = a, list(d[:i - 1]) + [d[i - 1] - 1, 0, 0]
    elif i >= 2:
        b, left = a, list(d[:i - 2]) + [d[i - 2] + 1, 0]
    else:
        b, left = a + 2, [0]
    return b, strip(left + y)


def fate(w, cap=10 ** 6):
    v = w
    for n in range(cap):
        u = nxt(v)
        if u is None:
            return "halt" if v[0] == 1 else "record", n
        if u == w:
            return "repeats", n + 1
        v = u
    return "not finished", cap


def main():
    n = 0
    for a in range(1, 6):
        for size in range(7 if a < 3 else 6):
            for d in itertools.product(range(5), repeat=size):
                w = a, strip(d)
                p, q = prv(w), nxt(w)
                assert p is None or nxt(p) == w
                assert q is None or prv(q) == w
                n += 1
    print("next and prev undo each other on", n, "words")

    ends = collections.Counter()
    for a in range(1, 5):
        for size in range(9):
            for d in itertools.product((0, 2, 4) if size < 8 else (0, 2), repeat=size):
                if not d or d[-1] == 0:
                    ends[fate((a, d))[0]] += 1
    print("words with only even digits:", dict(ends))

    rnd = random.Random(1)
    for m in range(6):
        ends, periods = collections.Counter(), collections.Counter()
        for _ in range(400):
            code = []
            while len(code) < rnd.choice((2, 6, 10)):
                code += [1] + [0] * (rnd.choice((1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5, 6)) - 1)
            f, n = fate((4, tuple([0] + code + [1, 0] * m + [2, 1, 0])))
            ends[f] += 1
            if f == "repeats":
                periods[n] += 1
        print("0 u (10)^%d 210:" % m, dict(ends), "periods", dict(periods) if periods else "none")


if __name__ == "__main__":
    main()
