"""Crossing table of single left units for the 1LE table: a unit's cells (left to right), the head entering from the
right end (on its last cell, moving left) or from the left end (on its first cell, moving right), run until it leaves
the unit. Units: digits 100/110/010 (0, 1, 2) and the separator 1010 ('s')."""
M = '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---'
S = 'ABCDEF'
TR = {}
for i, blk in enumerate(M.split('_')):
    for r in (0, 1):
        x = blk[3 * r:3 * r + 3]
        if x[0] != '-':
            TR[(S[i], r)] = (int(x[0]), 1 if x[1] == 'R' else -1, x[2])
CELLS = {0: [1, 0, 0], 1: [1, 1, 0], 2: [0, 1, 0], 's': [1, 0, 1, 0]}
def name(c):
    for k, v in CELLS.items():
        if v == c: return str(k)
    return ''.join(map(str, c))
def cross(u, st, side):
    c = list(CELLS[u]); p = len(c) - 1 if side == 'R' else 0; n = 0
    while 0 <= p < len(c):
        if (st, c[p]) not in TR: return 'HALT'
        w, d, s2 = TR[(st, c[p])]
        c[p] = w; p += d; st = s2; n += 1
        if n > 1000: return 'LOOP'
    return '%s %s -> %s (%d)' % ('left' if p < 0 else 'right', st, name(c), n)
for side in ('R', 'L'):
    for st in S:
        print('enter from %s in %s: ' % (side, st) + ' | '.join('%s: %s' % (u, cross(u, st, side)) for u in CELLS))
