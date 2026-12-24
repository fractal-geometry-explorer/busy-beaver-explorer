# write the pair list of visit 60 of the real run for selfcheck.cpp (run with ../ on the path)
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from visits import pairs, nextvisit
cur = [0] + [1] * 11 + [0, 0] + [1] * 3
for v in range(4, 60): cur = nextvisit(cur)
P = pairs(cur[1:]); print(60, len(P), *[x for p in P for x in p])
