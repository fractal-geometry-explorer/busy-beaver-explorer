"""Open separator cases with a long explicit left side (random units, then the top 10 and blank): run to the new
event and try to read the left side as units (digits 100/110/010, separators 1010, top 10) from the new event cell.
Reports how many reach an event, and how many read in the grammar with at most one junction cell."""
import sys, random
sys.path.insert(0, '.')
import stage_trans_gen as g
g.LW['s'] = (1, 0, 1)
CELL = {0: [1, 0, 0], 1: [1, 1, 0], 2: [0, 1, 0], 's': [1, 0, 1, 0]}
def parse(cells):          # cells left of the event cell, nearest first (leftwards); units start with their 0 cell
    out, i = [], 0
    while i < len(cells):
        if cells[i:] and all(c == 0 for c in cells[i:]): return out, 'blank'
        if cells[i:i + 3] == [0, 1, 0] and all(c == 0 for c in cells[i + 3:]): return out + ['top'], 'ok'
        hit = None
        for u, cs in CELL.items():
            lw = list(reversed(cs))       # leftwards from the unit's 0 cell
            if cells[i:i + len(lw)] == lw: hit = (u, len(lw)); break
        if hit is None: return out, 'stuck at %d' % i
        out.append(hit[0]); i += hit[1]
    return out, 'end'
rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
stats = {}
for t in range(N):
    cls = rnd.choice(['D2', 'D3', 'A'])
    head = rnd.choice([('s', 0), ('s', 's'), (0, 's')] + ([('s', 1), ('s', 2)] if cls == 'A' else []))
    us = head + tuple([0] * rnd.randrange(0, 12)) + tuple(rnd.choice([0, 1, 2, 's']) for _ in range(rnd.randrange(1, 10)))
    left = [0] + g.left_cells(us) + [0, 1, 0] + [0] * 60       # top `10` (leftwards 0,1,0?) then blank
    right = ([1 if cls == 'D2' else 0] + g.DR if cls[0] == 'D' else [1] + g.AR) + [0, 0, 0, 1] * 8 + [0, 1, 1, 0] + [0] * 40
    L, R, st, pos = list(left), list(right), 'D' if cls[0] == 'D' else 'A', 0
    res = 'noevent'
    for it in range(200000):
        if it and st == 'A' and R[:3] == [0, 1, 1] and R[3:7] != [0, 0, 1, 1] and pos != 0:
            got, why = parse(L)
            res = 'event, left reads ' + why
            break
        if not R or not L: res = 'edge'; break
        w, d, s2 = g.TR[(st, R[0])]
        R[0] = w
        if d == 'R': L.insert(0, R.pop(0)); pos += 1
        else: R.insert(0, L.pop(0)); pos -= 1
        st = s2
    stats[res] = stats.get(res, 0) + 1
    if 'stuck' in res and stats[res] <= 3:
        print(cls, us, res, ''.join(map(str, L[:40])))
print(stats)
