"""A halt from the blank-tape run of 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF when only counter lengths are changed.

The right end of the tape is a short list of numbers (README, "The right end alone").  CHAIN starts at the list of the run
from blank tape after 300 rounds.  Each step plays the given number of rounds and then changes the lengths of runs of 0
that are 6 or longer, to other lengths of 6 or more; nothing else is touched.  The last list halts.  So a property of
the lists that does not look at the counter lengths cannot prove that the machine runs forever.

    python3 redraws.py        plays every step with the rules of lean/Game.lean one move at a time (no shortcuts), finds
                              the starting list in the run from blank tape, and runs the machine itself on the last list
"""
import re
from itertools import groupby

CHAIN = [
    (0, "2 0' 0^9 2 4 0^29 6 4 0^2 2 0 2 0 1 0 end"),
    (599, "2 0' 0^10 2 4 0^3 4 0^4 2 4 0^11 2 4 0^12 2 4 0^12 2 0 2 0 1 0 end"),
    (599, "6 4 0^13 2 4 0^6 2 4 0^9 4 0 end"),
    (599, "6 0^11 2 4 0^15 2 4 0^7 4 0^7 2 4 0^21 2 4 0 6 2^2 0 end"),
    (599, "6 4 0^12 2 4 0^5 2 4 0^5 4 0^9 2 4 0^9 2 4 6 4 0^7 4 0 1 0 end"),
    (599, "2 0' 2 4 0^24 4 0^4 2 4 0^21 6 4 0^9 4 0 1 0 end"),
    (599, "6 0^10 2^2 0^19 2 4 0^19 2 4 0^11 2 4^2 0^3 2 6 0^2 6 4^2 0 end"),
    (599, "6 4 0^20 2 4 0^6 2 4 0^16 4 0^8 2 4 0^3 2 6 4 0^5 4 0 end"),
    (599, "6 4 2 4 0 2 4 0 4 0^21 2 4 0^12 2 6 4^3 0 2 0 end"),
    (599, "4 2 0^28 2 4 0^3 4 2 4 0^14 2 4 0^15 2 4 0^12 4 8 0 end"),
    (599, "2 0' 0^15 2 4 0^5 2^2 0^13 2 4 0^14 4 6 4 0^17 2 6 0 end"),
    (599, "6 4 0^16 2 4 0^10 4 0^26 2 4 0^10 2 4 0^11 2 0^27 2 6 4 0^22 4 0 end"),
    (599, "6 0^7 2 4 0^15 2 0^6 2 4 0^11 2 4 0^24 4 0 end"),
    (599, "4 0^5 2 4 0^8 2 4 0^8 4 0^19 2 4 0^7 2 4 0 2 0 end"),
    (599, "4 0^15 4 0^31 2 4 0^8 2 4 0^25 6 2^2 0 end"),
    (599, "4^2 0^29 2 4 0^9 4 0^25 2 4 0^16 6 2^2 0 end"),
    (599, "6 4 0^19 2 4 0^21 2 4 0^21 4 0^16 2 4 6 4 0^3 4 0 1 0 end"),
    (599, "2 0' 0^13 2 4 0^16 4 0^13 6 4 0^7 4 0 1 0 end"),
    (599, "4 0^7 2 4 0^18 4 0^28 2 4 0^20 4 2 4 0^2 2^2 4 6 4 0^7 4 0 end"),
    (599, "4^2 0^7 2 4 0^8 4 0^10 2 4 0 2 4 0^13 6^2 0^2 6 4 0^11 4 0 end"),
    (351, "6 0^26 2 4 6 4 0^13 2^2 6' 2 0 2 0^2 6 4 0^14 4 0 end"),
]
END = 10**9
TM = "1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF"


def move(L, R, t, B):
    """one move of the game; nearest entries last; returns (t, B), or None when the game stops"""
    def put(j, k):
        R.append((END if j == END else j - k, 0))

    def turn(m):
        near = L.pop() if L else 0
        R.append((m, 0))
        return near + 1, True

    j, marks = R.pop()
    if B:
        assert marks == 0
        if j == 0:
            return t + 3, False
        if j <= 2:
            L.extend([t + 1] if j == 1 else [t + 1, 0])
            return 2, False
        put(j, 3)
        return turn(t)
    if marks == 0:
        if j == 0:
            k, m = R.pop()
            R.append((k, m + 1))
            return turn(t - 1)
        if j == 1:
            return t + 4, False
        if j <= 3:
            L.extend([t + 2] if j == 2 else [t + 2, 0])
            return 2, False
        put(j, 4)
        return turn(t + 1)
    if marks == 1:
        if j == 0:
            L.extend([t, 0])
            return 2, False
        put(j, 1)
        return turn(t - 1)
    assert marks == 2
    if j == 0:
        return None
    L.extend([t, 0])
    put(j, 1)
    return 1, True


def parse(s):
    out = []
    for w in s.split():
        w, _, n = w.partition("^")
        marks = w.count("'")
        w = w.strip("'")
        out += [(END if w == "end" else int(w), marks)] * int(n or 1)
    return out


def show(X):
    out = []
    for (j, m), g in groupby(X):
        n = len(list(g))
        out.append(("end" if j == END else str(j)) + "'" * m + (f"^{n}" if n > 1 else ""))
    return " ".join(out)


def back(L, R, t, B):
    """is the head back in the middle?"""
    return B and t == 11 and R[-3:] == [(8, 0), (8, 0), (11, 0)]


def strip8(R):
    X = R[:-1]
    while X[-1] == (8, 0):
        X.pop()
    return X[::-1]


def one_round(X, middle=60):
    """the right end alone: from the middle to the right end and back; None = halt"""
    L, R, t, B = [10] * middle + [4], X[::-1] + [(4, 0), (3, 0)], 1, True
    while True:
        s = move(L, R, t, B)
        if s is None:
            return None
        t, B = s
        if len(L) < middle - 1 and all(a == 10 for a in L) and back(L, R, t, B):
            return strip8(R)
        assert L or t < 0, "middle too short"


def shape(X):
    """the list with every run of 6 or more zeros replaced by one sign"""
    out = []
    for x, g in groupby(X):
        n = len(list(g))
        out.append("counter" if x == (0, 0) and n >= 6 else (x, n))
    return out


def from_blank(target, moves=3 * 10**6):
    """the position of the run from blank tape where its right end is this list"""
    L, R, t, B = [], [(END, 0), (1, 0)], 1, True
    for n in range(moves):
        t, B = move(L, R, t, B)
        if t == 11 and 3 < len(L) < 8 and back(L, R, t, B) and L[-1] == 14 and strip8(R) == target:
            return n + 1, L, R


def machine(L, t, R, limit=10**8):
    """run the machine itself, state B, on the tape of a position (Pos.cfg in lean/Game.lean)"""
    rule = {}
    for s, r in zip("ABCDEF", TM.split("_")):
        for b in (0, 1):
            e = r[3 * b:3 * b + 3]
            rule[s, b] = None if e == "---" else (int(e[0]), 1 if e[1] == "R" else -1, e[2])
    left = "0".join("1" * a for a in L + [t])
    right = "".join("1" * m + ("" if j == END else "0" * j + "101") for j, m in R[::-1])
    tape = bytearray(10**5) + bytearray(map(int, left))
    at = len(tape)
    tape += bytearray(map(int, right)) + bytearray(10**5)
    s = "B"
    for n in range(limit):
        r = rule[s, tape[at]]
        if r is None:
            return n
        tape[at], d, s = r
        at += d


if __name__ == "__main__":
    X = parse(CHAIN[0][1])
    moves, L, R = from_blank(X)
    print("the run from blank tape has the first list after", moves, "moves of the game")
    left_part = R[len(X):]                       # the middle and the front segment
    for rounds, s in CHAIN[1:]:
        for _ in range(rounds):
            X = one_round(X)
        Y = parse(s)
        assert shape(X) == shape(Y), (show(X), s)
        X = Y
    last, n = X, 0
    while X is not None:
        X = one_round(X)
        n += 1
    print(f"{len(CHAIN) - 1} changes of lengths checked; the last list halts in round {n}")
    print("the machine itself, on the tape of the run with the last list as its right end, halts after",
          machine(L, 11, last[::-1] + left_part), "steps")
