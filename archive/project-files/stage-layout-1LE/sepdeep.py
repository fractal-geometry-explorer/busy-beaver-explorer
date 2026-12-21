"""Adaptive windows for changes of stage with separators among the nearest left units (1LE table).
Branches on the next left unit when the head leaves the explicit units in a state other than D, and adds zero Q
digits when it reads past the explicit right side. Run from the 0LB folder's py/ (imports stage_trans_gen)."""
import sys
sys.path.insert(0, '.')
import stage_trans_gen as g
g.LW['s'] = (1, 0, 1)
U = [0, 1, 2, 's']
def ev(L, R, st, pos):
    return st == 'A' and R[:3] == [0, 1, 1] and R[3:7] != [0, 0, 1, 1] and pos != 0
def where(left, right, st0):
    # run and also return final pos
    L, R, st, pos, k, n = list(left), list(right), st0, 0, 0, 0
    for it in range(50000):
        if it and ev(L, R, st, pos):
            return ('event', pos, k, n)
        if not R: return ('right', st)
        w, d, s2 = g.TR[(st, R[0])]
        if d == 'L' and not L: return ('left', st)
        R[0] = w
        if d == 'R': L.insert(0, R.pop(0)); pos += 1
        else: R.insert(0, L.pop(0)); pos -= 1
        st = s2; n += 1
        if not L and st == 'D':
            k += 1; L.insert(0, R.pop(0)); st, pos = 'E', pos + 1
    return ('loop',)
out = []
def explore(cls, us, j, depth):
    left = [0] + g.left_cells(us)
    if cls[0] == 'D':
        right, st0 = [1 if cls == 'D2' else 0] + g.DR + [0, 0, 0, 1] * j, 'D'
    else:
        right, st0 = [1] + g.AR + [0, 0, 0, 1] * j, 'A'
    r = where(left, right, st0)
    if r[0] == 'right' and j < 6:
        return explore(cls, us, j + 1, depth)
    if r[0] == 'left' and len(us) < depth:
        for u in U:
            explore(cls, us + (u,), j, depth)
        return
    out.append((cls, us, j, r))
for cls in ('D2', 'D3', 'A'):
    for u0 in U:
        for u1 in U:
            if 's' in (u0, u1):
                explore(cls, (u0, u1), 0, int(sys.argv[1]) if len(sys.argv) > 1 else 7)
from collections import Counter
print(Counter((o[0], o[3][0]) for o in out))
print('Q digits needed:', Counter(o[2] for o in out))
for o in out:
    if o[3][0] != 'event': print('OPEN', o)
for o in out:
    if o[3][0] == 'event': print('EV', o[0], ''.join(map(str, o[1])), 'q+%d' % o[2], 'shift %d lincs %d steps %d' % o[3][1:])
