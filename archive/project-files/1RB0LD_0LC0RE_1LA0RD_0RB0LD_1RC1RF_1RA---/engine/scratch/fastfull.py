import sys, re, gzip
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py')
from chain_check import full, parse, encs, wf, absorb, sci
def thr(rs):
    t = 1
    for r in reversed(rs):
        if isinstance(r, tuple): t = 2 * t - r[1]
        else: t = -(-t // 3)
    return t
worst = None; rows = []
for line in open(sys.argv[1]):
    m = re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+) li=(\d+) dt=(-?\d+) rel=([-+]\d+) ctx=(\d*)\|(\d+)', line)
    t, a, lo, li, dt, rel, left, right = m.groups()
    rs, rest = full(*parse(left))
    ok = encs(rs, rest) + '1101' == left and wf(rs) and absorb(rs, 3) is not None
    th = thr(rs); th0 = thr([(r[0], 0) if isinstance(r, tuple) else r for r in rs])
    # how far the +3 carry goes
    depth = next((i for i in range(len(rs)) if absorb(rs[:i + 1], 3) is not None), None)
    rows.append((int(li), t, int(dt), rel, len(rs), rest, th, th / th0, ok, depth))
    worst = th if worst is None else min(worst, th)
for r in rows:
    print('li=%d t=%s dt=%d rel=%s regions=%d end=%r calls-to-left-end=%s room=%.6f chainShape=%s carry-stops-in-region=%s' % (r[0], sci(r[1]), r[2], r[3], r[4], r[5], sci(r[6]), r[7], r[8], r[9]))
print('long P2s: %d; chainShape holds at %d; least calls to reach the left end: %d; max carry depth %d' % (len(rows), sum(r[8] for r in rows), worst, max(r[9] for r in rows)))
import collections
print('room:', collections.Counter(round(r[7], 3) for r in rows))
print('left ends:', collections.Counter(r[5] for r in rows))
