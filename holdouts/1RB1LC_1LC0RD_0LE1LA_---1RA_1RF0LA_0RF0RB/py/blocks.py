#!/usr/bin/env python3
"""The block map of 1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB (`next` of lean/BlockMap.lean) in Python.

A frame is (state, L, R): state A, C, E (head on a 0 between the lists) or F (head on the first cell of the right
list), L and R the lengths of the blocks of 1s on the two sides, LAST entry next to the head, each block followed by
one 0 (a gap 00 is an empty block).

  blocks.py check [N]       compare each move of the map with a plain simulator, on N random frames (default 6000)
  blocks.py run [SECONDS]   follow the run from blank tape with the two jumps of lean/FastMap.lean (default 30)
"""
import random
import sys
import time


def pop(X):
    return X.pop() if X else 0


def land(v, L, R):
    return ("C" if v & 1 else "A", L, R)


def move(f):
    """One move of the map, in place; None if the machine halts."""
    q, L, R = f
    if q == "A":
        l, r = pop(L), pop(R)
        if r == 0:
            R.append(l + 2 + pop(R))
            return land(l, L, R)
        if r == 1:
            return None
        s = pop(R)
        if s:
            L += [l + r - 1, 1]
            R.append(s)
            return ("A", L, R)
        L.append(l + r - 1)
        R.append(pop(R) + 3)
        return ("C", L, R)
    if q == "C":
        l = pop(L)
        R.append(0)
        if l == 0:
            return ("E", L, R)
        R.append(l - 1)
        return land(l - 1, L, R)
    if q == "E":
        L.append(pop(L) + 1)
        return ("F", L, R)
    r = pop(R)
    if r == 0:
        L.append(0)
        return ("F", L, R)
    if r == 1:
        R.append(pop(R) + 1)
        return ("C", L, R)
    if r == 2:
        return None
    if r == 3:
        L += [0, 1]
        return ("A", L, R)
    L.append(0)
    R.append(r - 2)
    return ("A", L, R)


def fast(f):
    """Many moves at once: all sweeps over an odd block, or the whole transfer at the left end; else one move."""
    q, L, R = f
    if q == "E" and len(R) > 1 and R[-1] == 0 and R[-2] & 1 and R[-2] >= 5 and (len(R) == 2 or R[-3] == 0):
        y = R[-2]
        k = (y - 1) >> 2
        while len(R) < 4:
            R.insert(0, 0)
        R[-2] = y - 4 * k
        R[-4] += 3 * k
        L.append(pop(L) + k)
        return f
    if q == "A" and not L and R and R[-1] >= 2 and not R[-1] & 1 and (len(R) == 1 or R[-2] == 0):
        v = R[-1]
        while len(R) < 3:
            R.insert(0, 0)
        R[-1] = 0
        R[-3] += 3 * v // 2
        return f
    return move(f)


TABLE = dict(zip(["A0", "A1", "B0", "B1", "C0", "C1", "D0", "D1", "E0", "E1", "F0", "F1"],
                 "1RB 1LC 1LC 0RD 0LE 1LA --- 1RA 1RF 0LA 0RF 0RB".split()))


def cells(X):
    """The blocks of X as cells, nearest first, without the blank tail."""
    t = []
    for a in reversed(X):
        t += [1] * a + [0]
    while t and not t[-1]:
        t.pop()
    return t


def tape(f):
    """(state, set of positions of 1s relative to the head)."""
    q, L, R = f
    off = 0 if q == "F" else 1
    return q, {-1 - i for i, c in enumerate(cells(L)) if c} | {off + i for i, c in enumerate(cells(R)) if c}


def check(n):
    rng = random.Random(1)
    halts = moves = 0
    for _ in range(n):
        m = rng.choice([3, 6, 12])
        f = (rng.choice("ACEF"), [rng.randint(0, m) for _ in range(rng.randint(0, 5))],
             [rng.randint(0, m) for _ in range(rng.randint(0, 5))])
        for _ in range(20):
            q, ones = tape(f)
            p, was = 0, str(f)
            f = move(f)
            moves += 1
            goal = tape(f) if f else None
            for _ in range(2000):
                w = TABLE[q + "01"[p in ones]]
                if w == "---":
                    break
                (ones.add if w[0] == "1" else ones.discard)(p)
                p += 1 if w[1] == "R" else -1
                q = w[2]
                if goal and q == goal[0] and {x - p for x in ones} == goal[1]:
                    break
            else:
                sys.exit(f"MISMATCH: next frame not met from {was}")
            if (w == "---") != (f is None):
                sys.exit(f"MISMATCH: halt from {was}")
            if f is None:
                halts += 1
                break
    print(f"{n} random frames, {moves} moves agree with the plain simulator, {halts} of them halts")


def run(sec):
    f, t0, moves, rounds, small, longest, show = ("A", [], []), time.time(), 0, 0, 0, 0, 16
    while time.time() - t0 < sec:
        if f[0] == "C" and not f[1]:  # a round starts
            rounds += 1
            blocks = f[2][::-1]
            longest = max(longest, sum(1 for b in blocks if b))
            if blocks[0] <= 5:
                small = rounds
            if rounds <= 18:
                print(rounds, [b for b in blocks if b])
            if rounds == show:
                print(f"round {rounds}: {moves} moves, 10^{int(sum(blocks).bit_length() * 0.30103)} cells")
                show *= 2
        f = fast(f)
        moves += 1
        if f is None:
            print("HALT after round", rounds)
            return
    size = int((sum(f[1]) + sum(f[2])).bit_length() * 0.30103)
    print(f"no halt: {rounds} rounds, {moves} moves, tape about 10^{size} cells, at most {longest} blocks at a round start;"
          f" the last round with a first block of at most 5 is round {small}")


if __name__ == "__main__":
    if sys.argv[1:2] == ["check"]:
        check(int(sys.argv[2]) if len(sys.argv) > 2 else 6000)
    elif sys.argv[1:2] == ["run"]:
        run(float(sys.argv[2]) if len(sys.argv) > 2 else 30)
    else:
        sys.exit(__doc__)
