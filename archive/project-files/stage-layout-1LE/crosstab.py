"""Left-walk crossing table (1LE table): the head at the boundary of a unit in walk state q, reading the cell c0 (its
right context c), about to move left onto the unit; run until it next needs a cell left of the unit (the next
boundary) or reads past the right context.  Prints steps, the next walk state, and the cells from the head on, i.e.
how the unit and the context are rewritten.  From symwalk.py: the walk states are E00/E001, A110, F010, D000, D001."""
import sys
sys.path.insert(0, '.')
import stage_trans_gen as g
TR = g.TR
LW = {0: (0, 1), 1: (1, 1), 2: (1, 0), 's': (1, 0, 1)}
def cross(q, ctx, u):
    L = list(LW[u]) + [0]
    R = list(ctx)
    n = 0
    while True:
        w, d, q2 = TR[(q, R[0])]
        if d == 'L' and not L:
            return n, q, R
        R[0] = w
        if d == 'R':
            if len(R) == 1: return n, 'RIGHT', R
            L.insert(0, R.pop(0))
        else:
            R.insert(0, L.pop(0))
        q = q2; n += 1
        if not L and q == 'D':
            return n, 'D-lincs?', R
        if n > 300: return n, 'LOOP', R
s = lambda R: ''.join(map(str, R))
for q, ctx in [('E', [0, 0, 0, 1, 1, 1]), ('E', [0, 0, 1, 1, 1, 1]), ('A', [1, 1, 0, 1, 1, 1]), ('F', [0, 1, 0, 1, 1, 1]),
               ('D', [0, 0, 0, 1, 1, 1]), ('D', [0, 0, 1, 1, 1, 1])]:
    for u in (0, 1, 2, 's'):
        n, q2, R = cross(q, ctx, u)
        print('%s %s  unit %s: %3d steps -> %s %s' % (q, s(ctx[:4]), u, n, q2, s(R)))
