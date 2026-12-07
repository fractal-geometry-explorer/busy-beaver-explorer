"""Every new drift b(j) - 5 b(j-1) of the F05 run, in the order the left-end events make them (as drifts.py of the
21 Nov assessment counts them), for the chart of pages/holdouts/collatz-hard.html.

usage: python3 drift_points.py MACHINE STEPS > points.json     # 1e100: 599 drifts, under 2 minutes
Each point is [left-end event, log10 step, log10 |drift|]; the page sums 2w/|drift| over them.
"""
import json
import math
import sys

import f05_run

h, _, _ = f05_run.run(sys.argv[1], float(sys.argv[2]))
seen, out = set(), []
for i, (s, _, blocks) in enumerate(h.top):
    for j in range(2, len(blocks)):
        d = blocks[j] - 5 * blocks[j - 1]
        if d not in seen:
            seen.add(d)
            out.append([i, round(math.log10(max(s, 1)), 2), round(math.log10(abs(d)), 3) if d else None])
json.dump(out, sys.stdout, separators=(",", ":"))
