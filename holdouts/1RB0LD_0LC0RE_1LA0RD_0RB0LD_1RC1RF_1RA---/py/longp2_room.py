"""How full the chain is at every long P2 of a `c/lp2full.c` log (computed, not proved).

usage: gcc -O2 -o lp2full c/lp2full.c && ./lp2full preov.txt 0 2354 2000000 > lp2.txt
       python3 py/longp2_room.py lp2.txt

For each long P2: the chain left of the window as in `py/chain_check.py --full`, whether `chainShape` holds, the
least number of calls at the window that would carry off the tape's left end (one pass from the far end: a digit b
needs 2t - b calls to pass t on, a x3 region ceil(t / 3)), that number over the same for the chain with every digit 0
("room"), and the region where the +3 stops."""
import os
import re
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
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
