"""Turn the 'T' lines of rounds.c (checkpoint rows) into the explainer's region.json.
T round k depth e steps tail : after round `round`, block length k, the round read `depth`-1 pairs of the region
(plus the block), the region has e pairs, `tail` = its last (up to) 240 pairs."""
import json, sys
rows = [l.split() for l in open(sys.argv[1]) if l.startswith('T ')]
cps = []; cur = None; prev = None
for p in rows:
    r, k, d, e = map(int, p[1:5]); steps = p[5]; tail = p[6] if len(p) > 6 else ''
    if prev is None or r != prev[0] + 1:
        cur = {"round": r, "rows": []}; cps.append(cur); prev = None
    start = prev[3] - (d - 1) if prev else None   # first region index rewritten by this round
    cur["rows"].append([r, steps, k, d, e, start, tail])
    prev = (r, k, d, e)
json.dump({"machine": "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC",
           "source": "holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/region/ (rounds.c, mkjson.py)",
           "fields": ["round", "steps", "k", "depth", "regionPairs", "firstRewritten", "tail"],
           "checkpoints": cps}, open(sys.argv[2], 'w'), separators=(',', ':'))
print(len(cps), 'checkpoints', sum(len(c['rows']) for c in cps), 'rows')
