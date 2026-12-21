"""Are the unbounded walks affine in the length of the 0 run?  For prefix P (separator cases), k zeros, then a tail
of up to 3 units, run with the opaque rest after the tail and report (event shift, increments, steps) for k = 0..12."""
import sys, itertools
sys.path.insert(0, '.')
import stage_trans_gen as g
g.LW['s'] = (1, 0, 1)
exec(open('/mnt/project-files/stage-layout-1LE/sepdeep.py').read().split('out = []')[0].split("g.LW['s'] = (1, 0, 1)")[1])
def one(cls, us):
    left = [0] + g.left_cells(us)
    right = ([1 if cls == 'D2' else 0] + g.DR if cls[0] == 'D' else [1] + g.AR) + [0, 0, 0, 1] * 4
    return where(left, right, 'D' if cls[0] == 'D' else 'A')
good = bad = 0; badl = []
for cls in ('D2', 'D3', 'A'):
    for P in [('s', 0), ('s', 's'), (0, 's'), ('s', 1), ('s', 2)]:
        for tl in itertools.product([1, 2, 's'], [0, 1, 2, 's'], [0, 1, 2, 's']):
            rs = [one(cls, P + (0,) * k + tl) for k in range(0, 13)]
            if not all(r[0] == 'event' for r in rs[3:]):
                bad += 1; badl.append((cls, P, tl, [r[0] for r in rs])); continue
            d = [tuple(rs[k + 1][i] - rs[k][i] for i in (1, 2, 3)) for k in range(3, 12)]
            if len(set(d)) == 1: good += 1
            else: bad += 1; badl.append((cls, P, tl, 'not affine', d[:3]))
print('affine for k >= 3:', good, 'not:', bad)
from collections import Counter
print(Counter(b[3] if isinstance(b[3], str) else tuple(b[3][3:5]) for b in badl))
for b in badl[:8]: print(b)
