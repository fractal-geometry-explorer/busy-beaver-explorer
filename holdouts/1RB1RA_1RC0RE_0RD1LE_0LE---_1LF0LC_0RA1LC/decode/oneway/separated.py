#!/usr/bin/env python3
"""Separated walls stay safe for many trips (exact, words of every length).

    python3 separated.py [TRIPS=60] [RANDOM=2000]

A word is a list of entries; one trip is the left-to-right rewriting `step` below, and the front arrives
after a 1 (state W, p = 2). `S(m)` is the set of words, of any length, in which no two neighbouring entries are even
in the word itself and after each of the next m trips. It is computed backwards as a finite automaton:
S(0) = no even pair, S(m+1) = words of S(0) whose image is in S(m). A word that would make an entry outside
0,1,2,3,4,6 or a value p > 5 is dropped, so the computed set can only be too small.

Then it is checked that S(m) contains every word of the separated form: entries 1, 3 and 4, where each stretch between
two consecutive 4s is not empty, not `1` and not `111` (the stretches before the first 4 and after the last are free).
A second, separate simulation of random words tests the rules and the result.
"""
import random
import sys
import time
from collections import deque

LETTERS = (0, 1, 2, 3, 4, 6)
START, KEEP = ("W", 2, 0), ("K", 0, 0)


def block(x, p):
    if x == 1:
        return [], p + 3
    if x % 2 == 0:
        return [1 + p] + [1] * (x // 2 - 1), 2
    return [2 + p] + [1] * ((x - 3) // 2), 2


def step(state, a):
    """(next state, entries written), or None for a halt."""
    k, p, x = state
    if k == "W":
        return ("S", p, a + 1), []
    if k == "S":
        if a == 0:
            return ("Z", p, x), []
        out, p = block(x, p)
        return (("W", p, 0), out) if a == 1 else (KEEP, out + [1 + p, a - 2])
    if k == "Z":
        return (KEEP, block(x + 3, p)[0] + [a]) if a else (("z", p, x), [])
    if k == "z":
        if a:
            return None
        out, p = block(x + 1, p)
        return KEEP, out + [1 + p]
    return state, [a]


# Automata are lists of {letter: state}; state 0 starts, a missing letter means "not in the set".
def minimise(d):
    """Drop states with no infinite continuation, merge equal states."""
    dead, into, left = [False] * len(d), [[] for _ in d], [len(r) for r in d]
    for i, r in enumerate(d):
        for t in r.values():
            into[t].append(i)
    todo = [i for i, n in enumerate(left) if n == 0]
    for i in todo:
        dead[i] = True
        for j in into[i]:
            left[j] -= 1
            if left[j] == 0:
                todo.append(j)
    d = [{a: t for a, t in r.items() if not dead[t]} for r in d]
    part, count = [0] * len(d), 1
    while True:
        names = {}
        part = [names.setdefault((part[i], tuple(sorted((a, part[t]) for a, t in r.items()))), len(names))
                for i, r in enumerate(d)]
        if len(names) == count:
            break
        count = len(names)
    number, order, out = {part[0]: 0}, [0], []
    for i in order:
        row = {}
        for a, t in d[i].items():
            if part[t] not in number:
                number[part[t]] = len(order)
                order.append(t)
            row[a] = number[part[t]]
        out.append(row)
    return out


def before(s):
    """Words of S(0) (hence of s) whose image is in s. s is prefix closed and contained in S(0)."""
    first = (0, START, 0)
    number, order, out = {first: 0}, [first], []
    for here, state, there in order:
        row = {}
        for a, here2 in s[here].items():
            move = step(state, a)
            if move is None or move[0][1] > 5:
                continue
            to = there
            for v in move[1]:
                to = s[to].get(v)
                if to is None:
                    break
            if to is None:
                continue
            nxt = (here2, move[0], to)
            if nxt not in number:
                number[nxt] = len(order)
                order.append(nxt)
            row[a] = number[nxt]
        out.append(row)
    return minimise(out)


def leaves(a, b):
    """A shortest word of a that is not in b, or None."""
    seen, todo = {(0, 0): ""}, deque([(0, 0)])
    while todo:
        x, y = here = todo.popleft()
        for c, t in a[x].items():
            if c not in b[y]:
                return seen[here] + str(c)
            nxt = (t, b[y][c])
            if nxt not in seen:
                seen[nxt] = seen[here] + str(c)
                todo.append(nxt)
    return None


NO_EVEN_PAIR = [{a: (a + 1) % 2 for a in LETTERS}, {a: 0 for a in LETTERS if a % 2}]
# states: before the first 4; just after a 4; stretch 1; 11; 111; any other stretch
SEPARATED = [{1: 0, 3: 0, 4: 1}, {1: 2, 3: 5}, {1: 3, 3: 5}, {1: 4, 3: 5, 4: 1}, {1: 5, 3: 5}, {1: 5, 3: 5, 4: 1}]


def simulate(word, trips):
    """Trips on one word; the last entries, not yet decided, are cut off. True if no even pair is seen."""
    for _ in range(trips):
        state, out = START, []
        for a in word:
            move = step(state, a)
            if move is None:
                return False
            state = move[0]
            out += move[1]
        word = out
        if any(x % 2 == 0 and y % 2 == 0 for x, y in zip(word, word[1:])):
            return False
    return True


def main():
    trips = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    t0, s = time.time(), minimise(NO_EVEN_PAIR)
    for m in range(trips + 1):
        if m:
            s = before(s)
        w = leaves(SEPARATED, s)
        if w is not None:
            sys.exit(f"not shown for {m} trips: {w}")
        if m % 10 == 0 or m == trips:
            print(f"S({m}): {len(s)} states, contains every separated word ({time.time() - t0:.0f} s)", flush=True)
    rng = random.Random(1)
    for _ in range(samples):
        word, q = [], 0
        while len(word) < 200:
            a = rng.choice([c for c in SEPARATED[q] for _ in range(1 if c != 4 else 2)])
            word.append(a)
            q = SEPARATED[q][a]
        if not simulate(word, trips):
            sys.exit(f"simulation disagrees: {word}")
    print(f"{samples} random separated words of 200 entries: no even pair in {trips} trips")


if __name__ == "__main__":
    main()
