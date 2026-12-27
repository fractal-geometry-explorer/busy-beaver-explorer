#!/usr/bin/env python3
"""The epoch map of 1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD, from the run on the right of the wall alone (the same
function as `emap` in lean/Reset.lean).

    python3 py/zonemap.py [epochs]      compare with epochs.py for the first 300 epochs, then print statistics
    python3 py/zonemap.py --residues K  the starting counters Y mod 2^K, with the tail T0 of the real run, that halt within K epochs
    python3 py/zonemap.py --ones        the tails 1^n that halt in one epoch

An epoch starts with a counter of Y a's (01) and a tail T.  When the counter has run out the machine stands on the right
of a wall (01)^N with `111 0 1 1^5 (01)^(Y mod 2) T` in front of it.  It leaves that side to the left in state B, and then
comes back in state D (two more a's in the wall), or in state C, and then the next epoch starts.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import epochs  # noqa: E402

TM = '1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD'
TAB = [[None if g[i + 2] == '-' else (int(g[i]), g[i + 1] == 'R', 'ABCDEF'.index(g[i + 2])) for i in (0, 3)]
       for g in TM.split('_')]
T0 = (1,) * 5 + (0, 1) * 8 + (1,) * 4 + (0, 1)


def emap(y, tail):
    """((y', tail'), steps on the right) or ('halt', steps)."""
    # both sides as stacks, nearest cell last
    b = list(reversed((1, 1, 1, 0, 1, 1, 1, 1, 1, 1) + ((0, 1) if y % 2 else ()) + tuple(tail)))
    a, q, i, n = [], 3, 0, 0
    while True:
        n += 1
        x = b.pop() if b else 0
        t = TAB[q][x]
        if t is None:
            return 'halt', n
        w, right, p = t
        if right:
            a.append(w)
        elif a:
            b.append(w)
            b.append(a.pop())
        elif q == 1 and x == 1:
            i, p = i + 1, 3
        else:
            assert q == 2 and x == 1 and b[-1] == 1, 'an exit that Reset.lean proves impossible'
            b.pop()
            c = 0
            while len(b) > 1 and b[-1] == 0 and b[-2] == 1:
                del b[-2:]
                c += 1
            while b and b[0] == 0:
                del b[0]
            return (5 * (y // 2) + 2 * i + c, tuple(reversed(b))), n
        q = p


def digits_to_cells(ds, end):
    r = []
    for d, e in ds:
        r += [1] * (5 * d) + [0, 1] * e
    return tuple(r) + tuple(map(int, end))


def main():
    if sys.argv[1:2] == ['--ones']:
        print([n for n in range(400) if emap(3, (1,) * n)[0] == 'halt'], '(Y odd)')
        print([n for n in range(400) if emap(2, (1,) * n)[0] == 'halt'], '(Y even)')
        return
    if sys.argv[1:2] == ['--residues']:
        k = int(sys.argv[2])
        for r in range(2, 2 + 2 ** k):
            y, t = r, T0
            for e in range(k):
                z, _ = emap(y, t)
                if z == 'halt':
                    print(f'Y = {r} mod 2^{e + 1}: halts in epoch {e + 1}')
                    break
                y, t = z
        return
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    y, t = 5, T0
    y2, t2, e2 = 5, [(1, 8)], '111101'
    moves = []
    for i in range(n):
        z, m = emap(y, t)
        assert z != 'halt', i
        y, t = z
        moves.append(m)
        if i < 300:
            y2, t2, e2, _ = epochs.epoch(y2, t2, e2)
            assert (y, t) == (y2, digits_to_cells(t2, e2)), i
    print(f'{n} epochs (first {min(n, 300)} equal to epochs.py); steps on the right: mean {sum(moves) / n:.0f}, '
          f'max {max(moves)}; tail of {len(t)} cells')
    c = math.log10(y) - n * math.log10(2.5)
    print(f'log10 Y = {n} log10(5/2) + {c:.9f}')


if __name__ == '__main__':
    main()
