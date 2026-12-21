"""Histogram of groups by far index (0 = leftmost) in the real run frames: which groups occur beyond the left part."""
import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
sys.path.insert(0, '/mnt/project-files/counter-of-counters-89727/halt')
from group_pass import groups as pg
from realleft import cells
H = collections.defaultdict(collections.Counter)
for line in open(sys.argv[1]):
    if not line[:1].isdigit(): continue
    s = cells(line.split()[1:]); lead = len(s) - len(s.lstrip('1'))
    if lead % 2: s = '0' + s
    g = pg(s)
    if not g: continue
    g = g[:-1]   # drop the near-end parse
    for j, x in enumerate(g): H['%d.%d' % x][min(j, 6)] += 1
for k in sorted(H): print(k, dict(sorted(H[k].items())))
