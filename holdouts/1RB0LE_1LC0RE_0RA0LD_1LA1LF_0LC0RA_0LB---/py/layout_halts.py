"""Which clean layouts halt, and how far the real run stays from them (0LB and 0LE tables of merged_port.py).

usage (from this folder): python3 layout_halts.py random [N [SEED]]   N random small layouts, each run for 20,000 steps
                          python3 layout_halts.py run [CHANGES]       the changes of era of the real run (jumps of wordchain.py)

A layout is N (base-3 digits), Z = 1^k and a clean chain.  `start` below: the digits of N, lowest first, begin 0*12+1; after
such a change of stage some cells next to N do not read as digits for a while.  `room` is the number of binary digits in the
right side less log2(3) times the number of words after Z: about 2^room events pass before the last word is full again."""
import math
import random
import re
import sys
from collections import Counter

import change_walk
import merged_port
import wordchain

TABLES = [merged_port.A + '1LA1LF_0LC0RA_0LB---', merged_port.A + '1LA1LF_0LC0RA_0LE---']
START = re.compile('0*12+1')


def halts(digits, k, chain, limit=20000):
    left = [0]
    for d in digits:
        left += change_walk.UNITS['d' + d]
    t = [0] * 600 + [1] + left[::-1] + [0] + [1, 0, 1, 0] * k + merged_port.cells(chain)[2:] + [0] * 400
    p, q = 601 + len(left), 'A'
    for n in range(limit):
        if (q, t[p]) not in change_walk.TR:
            return n
        t[p], d, q = change_walk.TR[q, t[p]]
        p += 1 if d == 'R' else -1
    return None


def rand(n=40000, seed=1):
    for M in TABLES:
        change_walk.load(M)
        g, size, begin = random.Random(seed), {}, Counter()
        for _ in range(n):
            pe, mx = g.choice([0, .3, .6]), g.choice([1, 2, 3])

            def word():
                return [] if g.random() < pe else [int(g.random() < .85) for _ in range(g.randint(1, mx))]
            chain = tuple((word(), word()) for _ in range(g.randint(1, 4)))
            digits = ''.join(g.choice('012') for _ in range(g.randint(0, 7)))
            h = halts(digits, g.choice([1, 1, 2]), chain) is not None
            c = size.setdefault(min(sum(len(q) + len(p) for q, p in chain) // 4 * 4, 12), [0, 0])
            c[0] += h
            c[1] += 1
            begin[h, bool(START.match(digits))] += 1
        print(M, n, 'random layouts:', begin[True, True] + begin[True, False], 'halt,', begin[True, True], 'of them with N = 0*12+1...;',
              'halting by digits in the chain (0-3, 4-7, 8-11, 12 or more):', [tuple(size[k]) for k in sorted(size)])


def run(changes=400):
    for M in TABLES:
        sim, room, begin = wordchain.Sim(wordchain.ptab(M)), [], 0
        while len(room) < changes:
            n, nw, tok = sim.run_to_event(10 ** 9)[0]
            words = wordchain.parse_words(tok)
            j, last = wordchain.jump(words) if words else (0, None)
            if not j:
                continue
            n, nw = wordchain.add_n(n, nw, j)
            begin += bool(START.match(''.join(str(n // 3 ** i % 3) for i in range(min(nw, 60)))))
            room.append(round(sum(map(len, last)) - math.log2(3) * (len(last) - 1)))
            sim.load(wordchain.tape_left(n, nw), wordchain.tape_right(last))
        print(M, changes, 'changes of era,', begin, 'with N = 0*12+1...; room at every 40th:', room[::40], 'least after the 30th:', min(room[30:]))


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    {'random': rand, 'run': run}[sys.argv[1]](*map(int, sys.argv[2:]))
