#!/usr/bin/env python3
"""How close the two runs come to a contact, and random stages of the same shape that halt.

  near.py near N     both runs to move N: an even run eats ones with pairs 0, 1; how the two counts differ (about 20 seconds for N = 150000)
  near.py halts T    random stages with the pattern of lean/Contact.lean, 1,500 moves each, T seconds
"""
import random
import sys
import time
from collections import Counter

from contact import inv
from lists import Fast, Halt


def near(n):
    for start in (1, 2):
        f, ev = Fast(start), []
        while f.moves < n:
            S, V = f.S, f.V
            if (f.moves > 1000 and len(S) >= 3 and S[-1][1] == 1 and S[-1][0] % 2 == 0 and S[-1][0] > 1 and S[-2][0] == 1
                    and len(V) >= 2 and V[-1][:2] == [1, 1] and V[-2][0] >= 2):
                u = S[-3][0]
                if u % 6 == 3 if len(S) == 3 else u % 2 == 0:
                    a, b = S[-2][1], V[-1][2]
                    ev.append((a - b - 1, max(a, b)))         # a contact follows if this is 0
            f.move()
        print(f"start {start}: {len(ev)} encounters above a run that is bad to stand on, {sum(d == 0 for d, _ in ev)} contacts")
        for m in (2, 4, 5, 8, 9):
            c = Counter(d % m for d, _ in ev)
            print(f"  difference mod {m}:", [c[i] for i in range(m)])
        c = Counter(m.bit_length() - abs(d).bit_length() for d, m in ev if m.bit_length() > 40)
        print("  leading binary digits in which the two counts agree:", sorted(c.items()))


def halts(seconds):
    random.seed(5)
    t, n, found = time.time(), 0, []
    while time.time() - t < seconds:
        lim = random.choice((8, 20, 60, 200))
        S = [[3 if random.random() < .5 else 6 * random.randint(0, lim) + random.choice((3, 1, 4)), 1]]
        r = 6 * random.randint(1, lim) + 2
        for _ in range(random.randint(0, 2)):
            S += [[1, random.randint(1, lim)], [3 * random.randint(1, lim) + 1, 1]]
        S += [[1, random.randint(1, lim)], [r, 1]]
        V = [[3, 0, 1], [4, 0, random.randint(1, 30)]]
        for _ in range(random.randint(1, 3)):
            V += [[random.randint(2, lim), 1, 1], [1, 1, random.randint(1, lim)]]
        f = Fast(1)
        f.S, f.V = [x[:] for x in S], [x[:] for x in V]
        s, v = f.lists()
        if not inv("B", s[::-1], v[::-1]):
            continue
        n += 1
        try:
            for _ in range(1500):
                f.move()
        except Halt:
            found.append((f.moves, S[::-1], V[::-1]))
    print(f"{n} random stages with the pattern, {len(found)} halt within 1,500 moves")
    for e in sorted(found)[:5]:
        print("  after", e[0], "moves: S =", e[1], " V =", e[2])


if __name__ == "__main__":
    {"near": near, "halts": halts}[sys.argv[1]](int(sys.argv[2]))
