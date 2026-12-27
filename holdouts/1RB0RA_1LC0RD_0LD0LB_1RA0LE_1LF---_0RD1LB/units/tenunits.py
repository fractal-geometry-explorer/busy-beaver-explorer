#!/usr/bin/env python3
"""Rows of ten ordinary units that halt; plain machine, blank tape on both sides.  The rows come from levels.cpp.

FIRST (twenty-second pass, RULE 1, from the first version of levels.cpp): every gap obeys the rule for neighbours.
SECOND (RULE 2, and RULE 1 of the present levels.cpp, 4 levels): besides, every pair of neighbours is of a kind that the
real run has, with at least its smallest gap up to 10^14 steps (realgaps_out.txt).

usage: python3 tenunits.py
"""
TM = {}
for s, w in zip('ABCDEF', '1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB'.split('_')):
    for r in (0, 1):
        t = w[3 * r:3 * r + 3]
        TM[s, r] = None if t == '---' else (int(t[0]), 1 if t[1] == 'R' else -1, t[2])

# (m, z) is 111 (01)^m and z zeros; numbers are free cells.  G: any multiple of 4
FIRST = ['G+2', (1, 2), 'G+2', (0, 2), 60, (3, 4), 'G+2', (0, 4), 10, (2, 4), 'G+2', (0, 4), 10, (2, 2), 'G', (1, 2),
         12, (0, 4), 10, (0, 4)]
SECOND = ['G+2', (1, 2), 'G+2', (0, 2), 60, (3, 2), 'G+2', (1, 2), 12, (0, 4), 'G+2', (0, 4), 10, (2, 2), 'G', (1, 2),
          12, (0, 4), 10, (0, 4)]

# smallest gap in the real run (realgaps_out.txt): zeros and min(2m, 2) of the left unit, zeros and min(2m, 4) of the
# right unit, free cells mod 4; None: never.  Only the kinds used here.
REAL = {(2, 2, 2, 0, 2): 10, (2, 0, 4, 4, 0): 0, (2, 0, 2, 4, 0): 4, (4, 2, 4, 0, 2): None,
        (4, 0, 4, 4, 2): 2, (4, 0, 2, 4, 2): 2, (2, 2, 2, 2, 0): 4, (2, 2, 4, 0, 0): 0, (4, 0, 4, 0, 2): 10,
        (2, 2, 2, 2, 2): 10}


def allowed(a, b, gap):
    """The rule for neighbours (twelfth pass)."""
    if b == (0, 2): return gap % 4 == (2 if a[1] == 2 else 0)
    if b in ((0, 4), (1, 2)): return gap % 4 == 2 if a == (0, 2) else gap % 2 == 0
    return gap % 4 == (0 if a[1] == 2 else 2)


def real(a, b, gap):
    least = REAL.get((a[1], min(2 * a[0], 2), b[1], min(2 * b[0], 4), gap % 4))
    return least is not None and gap >= least


def free(x, g): return x if isinstance(x, int) else g + int(x[1:] or 0)
def alternate(n): return [(n - i + 1) % 2 for i in range(n)]             # the cell in front of 111 is 0


def tape(row, g):
    cells = []
    for x in row:
        cells += [1, 1, 1] + [0, 1] * x[0] + [0] * x[1] if isinstance(x, tuple) else alternate(free(x, g))
    return cells


def run(cells, limit, side):
    """Starts in state A on the blank cell in front of the row."""
    cells = [0] * side + cells + [1 - i % 2 for i in range(40)] + [0] * side
    x, s, n = side - 1, 'A', 0
    while n < limit and 0 <= x < len(cells):
        a = TM[s, cells[x]]
        if a is None: return n, x - side
        cells[x], x, s = a[0], x + a[1], a[2]
        n += 1
    return None, None


for name, row in (('first', FIRST), ('second', SECOND)):
    pairs = [(row[i], row[i + 2], free(row[i + 1], 40)) for i in range(1, len(row) - 2, 2)]
    print('%s row: %d of 9 gaps obey the rule for neighbours, %d of 9 are of a kind and size the real run has'
          % (name, sum(allowed(*p) for p in pairs), sum(real(*p) for p in pairs)))
    for G in (20, 40, 60, 100, 200):
        n, x = run(tape(row, G), 10 ** 7, 1000)
        print('  G = %d, row of %d cells:' % (G, len(tape(row, G))), 'halts after %d steps at cell %d' % (n, x) if n else 'does not halt')
