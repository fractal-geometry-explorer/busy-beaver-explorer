"""Histogram of every group p.q on the real tape (B-right frames, /tmp/bright.txt up to 3e9 steps)."""
import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
from group_pass import groups as pg
from realleft import cells
H = collections.Counter(); bad = 0; n = 0
for line in open(sys.argv[1]):
    if not line[:1].isdigit(): continue
    toks = line.split(); s = cells(toks[1:])
    lead = len(s) - len(s.lstrip('1'))
    if lead % 2: s = '0' + s
    g = pg(s)
    if not g: bad += 1; continue
    n += 1
    for x in set(g): H[x] += 1
print('frames', n, 'unparsed', bad)
for k, v in sorted(H.items()): print('%d.%d' % k, v)
