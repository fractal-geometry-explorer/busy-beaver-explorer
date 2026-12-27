#!/usr/bin/env python3
"""What the odd gap of 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB--- does to the list of gaps.

Each time the digits are used up the gaps (far to near) are a 1 or a 7, then gaps that are 2 mod 3, then one odd gap.
`walk` follows the odd gap through the list without the digits.  Whether it halts depends on the part of the list it
has not reached only through a state of a small automaton, which reads the gaps from the far end.  In the state SAFE no
continuation of the list leads to a halt.  Measured and tested here, not proved.

usage: oddgap.py automaton            the automaton, and the test of `walk` against the token rules (10 s)
       oddgap.py run SECONDS          the real lists: where each one becomes safe, and how far the odd gap gets
"""
import itertools
import random
import sys
import time

from tokens import Frame, Halt, bad, jump, room, start, step

# NEXT[state][0 for a gap 2 mod 6, 1 for a gap 5 mod 6]; the start state, after the far gap 1 or 7, is 0
NEXT = [(1, 1), (2, 3), (3, 2), (4, 5), (1, 6), (7, 8), (6, 6), (5, 4), (6, 1)]
SAFE = 6


def walk(gaps):
    """follow the odd gap, the last one of the list: (how it ends, number of gaps left at that point)"""
    L = list(gaps)
    while True:
        b, i, q = L[-1], len(L) - 1, L[-1] // 3
        if b % 3 == 2:
            return "gone", i
        if i == 0:
            return "end", 0
        g = L[-2]
        if b % 3 == 0:
            L.pop()
            L[-1] = g - 1 if q % 2 == 0 else g - 2
            continue
        if g == 1:
            return "halt", i
        L.pop()
        if g == 0:
            return "gone", i
        if g == 2:
            L.pop()
            if not L:
                return "end", 0
            if q % 2 == 0:
                L[-1] += 1
            continue
        L[-1] = g - 3
        n = 3 * q + 5
        while True:
            if not L:
                return "end", 0
            g = L[-1]
            if g == 1 and len(L) > 1 and L[-2] == 1:
                return "halt", i
            if g < 2:
                return "gone", i
            n += 3
            if g == 2:
                L.pop()
                continue
            L[-1] = g - 3
            break
        L.append(n - 1)


def safe_at(gaps):
    """index at which the list, read from the far end, reaches SAFE, or None"""
    q = 0
    for i, g in enumerate(gaps[1:], 1):
        if g % 3 != 2:
            return None
        q = NEXT[q][g % 6 == 5]
        if q == SAFE:
            return i
    return None


def automaton():
    """recompute NEXT: two lists are the same state if the same endings of up to four gaps lead to a halt"""
    kinds = [2, 5, 8, 11, 14, 17]
    ends = [list(e) + [b] for m in range(4) for e in itertools.product(kinds[:5], repeat=m) for b in (0, 1, 3, 4)]
    states, reps, table = {}, [], []

    def state(L):
        s = tuple(walk(L + e)[0] == "halt" for e in ends)
        if s not in states:
            states[s] = len(reps)
            reps.append(L)
        return states[s], s

    assert state([1])[0] == 0 and state([7])[0] == 0
    while len(table) < len(reps):
        i = len(table)
        row = [state(reps[i] + [g])[0] for g in kinds]
        assert len(set(row[0::2])) == 1 and len(set(row[1::2])) == 1
        table.append((row[0], row[1]))
    assert table == NEXT, table
    assert not any(state(reps[SAFE])[1])
    print("%d states, only state %d has no ending of up to four gaps that halts" % (len(table), SAFE))


def machine_halts(gaps, limit=4000):
    """the token rules from the list of gaps, with many digits: do they halt before the odd gap is gone?"""
    digits = [[5, 40]] + [[0, 1], [1, 2], [2, 1]] * 10 + [[0, 300]]
    f = Frame(list(gaps), 0, digits, 2)
    try:
        for i in range(limit):
            t = room(f)
            if t:
                jump(f, t)
            if i > 3 and (not f.D or (f.n % 3 == 0 and all(g % 3 == 2 for g in f.L[1:]))):
                return False
            if f.n == 0 and bad(f) and len(f.L) == 1:
                return False
            step(f)
    except Halt:
        return True
    return False


def test_walk():
    random.seed(3)
    halts = 0
    for _ in range(3000):
        L = [random.choice([1, 7])] + [random.choice([2, 5, 8, 11, 14]) for _ in range(random.randint(1, 9))]
        L.append(random.choice([0, 1, 3, 4, 6, 7, 9, 10]))
        h = machine_halts(L)
        assert h == (walk(L)[0] == "halt"), L
        halts += h
    print("3000 random lists: walk and the token rules agree, %d halt" % halts)
    count = 0
    while count < 3000:
        L = [random.choice([1, 7])] + [random.choice([2, 5, 8, 11, 14]) for _ in range(random.randint(5, 14))]
        if safe_at(L) is None:
            continue
        L.append(random.choice([0, 1, 3, 4, 6, 7, 9, 10]))
        assert not machine_halts(L), L
        count += 1
    print("3000 random safe lists: none halts")


def run(seconds):
    f, s, resets, t0 = *start(), 0, time.time()
    last = None
    while time.time() - t0 < seconds:
        t = room(f)
        if t:
            s += jump(f, t)
        if not f.D:
            resets += 1
            if f.n == 0 and resets > 10:
                i, (end, left) = safe_at(f.L[:-1]), walk(f.L)
                print("reset %3d, 2^%d steps: %4d gaps, safe from gap %s on, the odd gap gets through %d gaps (%s)"
                      % (resets, s.bit_length() - 1, len(f.L), i, len(f.L) - 1 - left, end))
                if i is None:
                    last = resets
        s += step(f)[1]
    print("last list without a safe part: reset", last)


if __name__ == "__main__":
    if sys.argv[1:2] == ["automaton"]:
        automaton()
        test_walk()
    elif sys.argv[1:2] == ["run"]:
        run(float(sys.argv[2]))
    else:
        sys.exit(__doc__)
