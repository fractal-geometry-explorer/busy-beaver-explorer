#!/usr/bin/env python3
"""Few starting lists lead to a halt: the counts behind lean/Few.lean.

A state (L, R) of the block map holds the lengths minus 1 of the blocks left and right of the head, nearest first.

  bound   compares the map with the machine on small states, and counts, for several fixed lists A, B, R, the x < 2^12 for
          which (A + [x + 1] + B, R) halts within n + 1 moves, against 5^(n + 1)
  pairs   pairs of starts x < z with the same history: the order `Ord` of lean/Few.lean at every move, and not both halt
  late    how many x < 2^12 halt from ([x + 1], []) within 10, 100, 1,000 and 10,000 moves
"""
import itertools
import random
import sys

TM = "1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF"
LISTS = [([], [], []), ([], [], [0, 3]), ([], [7, 2], [1]), ([4], [9], []), ([3, 0, 6], [2], [5, 5])]


def add(k, lst):
    if not lst:
        return [k - 1] if k else []
    return [lst[0] + k] + lst[1:]


def step(s):
    """(kind, next state); the next state is None at a halt."""
    (a, *L), R = s
    q, new = a // 2, add(a // 2, R)
    if a % 2:
        return 0 if a == 1 and not R else 1, (add(q + 1, L), [0] + new)
    if not new:
        return 2, (add(q + 3, L), [])
    if new == [0]:
        return 2, (add(q + 6, L), [])
    if new[0] == 0:
        return 3, None
    if new[0] == 1:
        return 0, (add(q + 4, L), add(1, new[1:]))
    return 3, (new[:0:-1] + [new[0] - 2] + add(q + 4, L), [0])


def machine(s, target, most=10**5):
    """Runs the machine from the tape of s until it shows the tape of target (or halts, if target is None)."""
    def tape(t):
        cells, p = {}, -1
        for a in t[0]:
            for _ in range(a + 1):
                cells[p] = 1
                p -= 1
            p -= 1
        p = 1
        for a in t[1]:
            for _ in range(a + 1):
                cells[p] = 1
                p += 1
            p += 1
        return cells
    rows = [[r[i:i + 3] for i in (0, 3)] for r in TM.split("_")]
    cells, pos, q = tape(s), 0, 3
    goal = None if target is None else set(tape(target))
    for _ in range(most):
        r = rows[q][cells.get(pos, 0)]
        if r[0] == "-":
            return target is None
        if r[0] == "1":
            cells[pos] = 1
        else:
            cells.pop(pos, None)
        pos += 1 if r[1] == "R" else -1
        q = ord(r[2]) - 65
        if goal is not None and q == 3 and pos not in cells and {p - pos for p in cells} == goal:
            return True
    return False


def halt_move(s, most):
    for k in range(1, most + 1):
        s = step(s)[1]
        if s is None:
            return k
    return None


def le(u, v):
    return len(u) == len(v) and all(x <= y for x, y in zip(u, v))


def bound():
    n = 0
    for left, right in itertools.product((1, 2), (0, 1, 2)):
        for t in itertools.product(range(6), repeat=left + right):
            s = (list(t[:left]), list(t[left:]))
            assert machine(s, step(s)[1]), s
            n += 1
    print(f"{n} moves agree with the machine")
    for A, B, R in LISTS:
        t = [halt_move((A + [x + 1] + B, R), 8) for x in range(2**12)]
        row = [sum(1 for k in t if k is not None and k <= n + 1) for n in range(8)]
        assert all(c < 5**(n + 1) for n, c in enumerate(row))
        print(f"A = {A}, B = {B}, R = {R}: halts within 1..8 moves", row)


def pairs():
    random.seed(1)
    n = 0
    for _ in range(4000):
        A, B, R = random.choice(LISTS)
        x = random.randrange(2**12)
        s, t = ((A + [y + 1] + B, R) for y in (x, x + 2**random.randrange(1, 12)))
        while True:
            assert le(s[0], t[0]) and le(s[1], t[1]) and s[0] != t[0], (s, t)
            n += 1
            (k, u), (m, v) = step(s), step(t)
            assert u is not None or v is not None, (s, t)
            if k != m or u is None or v is None:
                break
            s, t = u, v
    print(f"{n} pairs of states with the same history: all in order, none halts twice")


def late():
    t = [halt_move(([x + 1], []), 10000) for x in range(2**12)]
    print("halts of 4,096 starts within 10, 100, 1,000, 10,000 moves:",
          [sum(1 for k in t if k is not None and k <= m) for m in (10, 100, 1000, 10000)])


if __name__ == "__main__":
    {"bound": bound, "pairs": pairs, "late": late}[sys.argv[1] if len(sys.argv) > 1 else "bound"]()
