import sys, itertools
sys.path.insert(0, '.')
import stage_trans_gen as g
g.LW['s'] = (1, 0, 1)          # separator 1010: cells left of its 0 cell, leftwards
def ev(L, R, st, pos):
    return st == 'A' and R[:3] == [0, 1, 1] and R[3:7] != [0, 0, 1, 1] and pos != 0
res = {}
U = [0, 1, 2, 's']
for cls in ('D2', 'D3', 'A'):
    for n in (1, 2, 3):
        for us in itertools.product(U, repeat=n):
            if 's' not in us: continue
            left = [0] + g.left_cells(us)
            if cls[0] == 'D':
                right, st0 = [1 if cls == 'D2' else 0] + g.DR, 'D'
            else:
                right, st0 = [1] + g.AR, 'A'
            try:
                segs = g.run_until(left, right, st0, ev)
                # recompute pos
                L, R, st, pos = list(left), list(right), st0, 0
                k = sum(1 for s in segs if s[0] == 'linc')
                steps = sum(s[1] for s in segs if s[0] == 'steps')
                out = 'event lincs=%d steps=%d' % (k, steps)
            except g.Fail as e:
                out = 'FAIL ' + str(e)
            res[(cls, us)] = out
for k, v in res.items():
    print(k, v)
