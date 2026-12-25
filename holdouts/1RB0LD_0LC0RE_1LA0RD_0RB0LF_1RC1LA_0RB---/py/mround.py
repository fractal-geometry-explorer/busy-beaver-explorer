"""One round of the outermost rare events of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---, as a map on the left side alone.

Mirrored table and notation as in mtop.py: V is one visit to the left side, HEAD = s s s s s 1 s 0 1 are the 33 cells
next to every type A event.  If the left side at a type A event is HEAD y, then (proved in lean/MRound.lean, for
every y at which the visits come back)

    at the type B event of that round   V^3(y)
    at the next type A event            HEAD V^3(10 V^3(y))

so with z = V^3(y) one round is z -> V^6(10 z).  `reach(z)` is an upper bound (tested, not proved) for the number of
visits after which the extra cells made by the 10 are gone; if it is at most 6, the next z has no extra cell again.

usage: python3 py/mround.py check ROUNDS   the law against the follower of mtop.py (150: 6 seconds, 480: 2 minutes)
       python3 py/mround.py far ROUNDS     the law on its own from round 7 on, with reach(z) (2500: a minute)
       python3 py/mround.py life CELLS     reach(z) against the visits needed, all z without extra cell (24: 3 seconds)
       python3 py/mround.py free           a z that halts if the numbers of visits between the 10s are chosen freely
"""
import math
import sys

from mtop import DIGIT, TYPE, plain, rare_events, units, visits

HEAD = '1010' * 5 + '110' + '1010' + '010110'
CELLS = {'s': '1010', **{str(d): c for c, d in DIGIT.items()}}
ROUND7 = '1010' * 3 + '100110100' + '010010' + '1010' + '010' + '1'     # y in round 7
FREE = '0101001001001001001001001001001101001101001001', (613, 531, 74, 3, 277)


def reach(z):
    """The visits to z that get through the cells the 10 runs over: 3 per digit, 1/2 per separator, the maximum of the
    prefixes that end in a digit.  The 10 runs over s, 0 and 1 (a 1 adds one to what follows); at a 2 it stops, runs on
    over further 2s, and is used up at the first 0 or 1 after that, or starts again after an s.  As logarithm to base 2."""
    size, top, carry, at2 = 0, -math.inf, 0, False
    for c in units(z) + '1' * 9:
        if c == 's':
            size, carry, at2 = size - 1, 2 * carry, False
            continue
        carry, c = divmod(carry + int(c), 3)
        size += math.log2(3)
        top = max(top, size)
        if at2:
            if c < 2:
                break
        elif c == 1:
            carry += 1
        elif c == 2:
            at2 = True
    return top


def check(rounds):
    left, a, good, bad = {}, 0, [0, 0], []
    for cell, kind, y, x, _, _ in rare_events():
        ty = TYPE.get(x, 'x')
        a += ty == 'A'
        if ty == 'x':
            continue
        if ty == 'B' and left.get('A', '').startswith(HEAD):
            ok = y == visits(left['A'][len(HEAD):], 3)
        elif ty == 'A' and 'B' in left:
            ok = y == HEAD + visits('10' + left['B'], 3)
        else:
            left[ty] = y
            continue
        left[ty] = y
        good[ty == 'A'] += ok
        if not ok:
            bad.append((a, ty))
        if a == rounds:
            break
    print('up to round %d: A to B by the law %d times, B to the next A %d times; not by the law: %s'
          % (rounds, good[0], good[1], bad or 'none'))


def far(rounds):
    z, worst, big = visits(ROUND7, 3), [], []
    for r in range(7, rounds + 1):
        h = reach(z)
        worst.append((h, r))
        if h > math.log2(6):
            big.append(r)
        z = visits('10' + z, 6)
        if not plain(z):
            raise SystemExit('extra cell left after round %d' % r)
        if r % 500 == 0 or r == rounds:
            u = units(z)
            late = max((w for w in worst if w[1] > r - 500))
            print('round %d: %d separators in front, %d cells; largest log2(reach) in the last 500 rounds %.0f (round %d)'
                  % (r, len(u) - len(u.lstrip('s')), len(z), *late), flush=True)
    print('reach above 6 in rounds', big)


def life(cells):
    def sides(p, n):
        yield p
        for u, c in CELLS.items():
            if len(c) <= n:
                yield from sides(p + c, n - len(c))
    n, worst = 0, 0
    for z in sides('', cells):
        if not z:
            continue
        w, j = '10' + z, 0
        while not plain(w):
            w, j = visits(w, 1), j + 1
        n += 1
        worst = max(worst, j / 2 ** max(0, reach(z)))
    print('%d sides without extra cell, up to %d cells: no halt, visits needed / max(1, reach) at most %.3f' % (n, cells, worst))


def free():
    z, times = FREE
    print('z =', units(z), '(%d cells)' % len(z))
    for n in times:
        z = '10' + z
        for k in range(n):
            z = visits(z, 1)
        print('10 in front, then %d visits: %s' % (n, units(z)))


if __name__ == '__main__':
    sys.setrecursionlimit(10 ** 6)
    {'check': lambda: check(int(sys.argv[2])), 'far': lambda: far(int(sys.argv[2])),
     'life': lambda: life(int(sys.argv[2])), 'free': free}[sys.argv[1]]()
