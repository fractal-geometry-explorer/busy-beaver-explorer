"""Halts from the blank-tape runs of 1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF and its twin
1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF when only counter lengths are changed.

The right end of the tape is a short list of numbers (README, "The right end alone").  Each chain in chains.json starts at
the list of a run from blank tape after 300 rounds.  Each step [n, list] plays n rounds and then changes the lengths of some
runs of 0 to the ones in `list`: only runs of at least `smallest_changed` zeros, by multiples of `modulus`, and the new
lengths are at least `smallest_changed` too.  Nothing else is touched.  The last list halts.  So a set of lists that knows
these lengths only modulo `modulus` cannot prove that the machine runs forever.

    python3 redraws.py        plays every step with the rules of lean/Game.lean one move at a time (no shortcuts), finds
                              the starting list in the run from blank tape, and runs the machine itself with the last
                              list as the right end of the tape
"""
import json
import os
from itertools import groupby
from multiprocessing import Pool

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


def allowed(X, Y, modulus, low):
    """is Y the list X with allowed changes of lengths?"""
    x, y = ([(a, len(list(g))) for a, g in groupby(Z)] for Z in (X, Y))
    return len(x) == len(y) and all(
        a == b and (m == n or a == (0, 0) and min(m, n) >= low and (m - n) % modulus == 0)
        for (a, m), (b, n) in zip(x, y))


def from_blank(target, first, moves=3 * 10**6):
    """the position of the run from blank tape where its right end is this list"""
    L, R, t, B = [], [(END, 0), (first, 0)], 1, True
    for n in range(moves):
        t, B = move(L, R, t, B)
        if t == 11 and 3 < len(L) < 8 and back(L, R, t, B) and L[-1] == 14 and strip8(R) == target:
            return n + 1, L, R


def machine(L, t, R, limit=10**9):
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


def check(c):
    X = parse(c["first"])
    # from blank tape this machine starts from the segments `1 end`, the twin (state B of this table) from `0 end`
    moves, L, R = from_blank(X, 1 if c["start_state"] == "A" else 0)
    left_part = R[len(X):]                       # the middle and the front segment
    for rounds, s in c["changes"]:
        for _ in range(rounds):
            X = one_round(X)
        Y = parse(s)
        assert allowed(X, Y, c["modulus"], c["smallest_changed"]), (show(X), s)
        X = Y
    last, n = X, 0
    while X is not None:
        X = one_round(X)
        n += 1
    assert n == c["halts_in_round"]
    steps = machine(L, 11, last[::-1] + left_part)
    return (f"{'this machine' if c['start_state'] == 'A' else 'the twin'}, multiples of {c['modulus']}, runs of "
            f"{c['smallest_changed']} or more: first list after {moves:,} moves, {len(c['changes'])} changes, "
            f"halt in round {n}; the machine itself halts after {steps:,} steps")


if __name__ == "__main__":
    chains = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "chains.json")))
    with Pool() as pool:
        for line in pool.imap(check, chains):
            print(line, flush=True)
