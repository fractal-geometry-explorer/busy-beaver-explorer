"""Is there always room in the chain?  The room is (binary digits of all words) - log2(3) * (number of words), in bits.

usage (from this folder): python3 room.py [CHANGES]      880 changes take 4 to 10 min for each of the two tables

Follows the run from blank tape over CHANGES changes of era (jumps of wordchain.py, each change run cell by cell) and compares
- the room with the width of N, which can lose all its digits to one run of zeros and twos at its low end (era_rule.py);
- those runs with the runs of a random number in base 3;
- and gives the chance that the room is ever used up, in a model with independent changes: the room gains what it gained in
  one of the changes seen and loses log2(3) per digit of a random run of zeros and a random run of twos."""
import math
import sys
from collections import Counter

import wordchain
from layout_halts import TABLES

L3 = math.log2(3)


def low_runs(n, width):
    """lengths of the runs 0^i and 2^j in N = 0^i d 2^j ..., lowest digit first"""
    i = j = 0
    while i < width and n % 3 == 0:
        n, i = n // 3, i + 1
    n //= 3
    while i + j + 1 < width and n % 3 == 2:
        n, j = n // 3, j + 1
    return i, j


def follow(table, changes):
    """(room, log2 of the events up to the change, i, j, width of N) at every change of era"""
    sim, rows = wordchain.Sim(wordchain.ptab(table)), []
    while len(rows) < changes:
        n, width, tokens = sim.run_to_event(10 ** 9)[0]
        words = wordchain.parse_words(tokens)
        if not words:
            continue
        events, last = wordchain.jump(words)
        if not events:
            continue
        n, width = wordchain.add_n(n, width, events)
        rows.append((sum(map(len, words)) - L3 * len(words), events.bit_length() - 1, *low_runs(n, width), width))
        sim.load(wordchain.tape_left(n, width), wordchain.tape_right(last))
    return rows


def decay(gains):
    """the positive root t of E exp(-t * change of the room) = 1: the room r is ever used up with chance about exp(-t r)"""
    def excess(t):
        return sum(math.exp(-t * g) for g in gains) / len(gains) * ((2 / 3) / (1 - math.exp(t * L3) / 3)) ** 2 - 1
    lo, hi = 1e-4, math.log(2) - 1e-9
    assert excess(lo) < 0 < excess(hi)
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if excess(mid) < 0 else (lo, mid)
    return lo


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    changes = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    for table in TABLES:
        rows = follow(table, changes)
        gap = [r[0] - L3 * r[4] for r in rows]
        late = rows[20:]
        gains = [b[0] - a[0] + L3 * (a[2] + a[3]) for a, b in zip(late, late[1:])]
        t = decay(gains)
        print(table, f'{changes} changes of era, no halt; the last era has about 2^{rows[-1][1]} events', sep='\n  ')
        print(f'  room at the end {rows[-1][0]:.0f} bits; room - log2(3) * (width of N) between {min(gap):.1f} and {max(gap):.1f}')
        for name, k in (('zeros', 2), ('twos', 3)):
            c = Counter(r[k] for r in rows)
            print(f'  runs of {name}, length: seen (random digits):',
                  ', '.join(f'{m}: {c[m]} ({changes * 2 / 3 ** (m + 1):.0f})' for m in range(6)), '; longest', max(c))
        print(f'  mean change of the room {(late[-1][0] - late[0][0]) / (len(late) - 1):.2f} bits; '
              f'model: used up from here with chance about 10^{-t * rows[-1][0] / math.log(10):.0f}')
