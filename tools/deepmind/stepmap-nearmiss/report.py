"""Compact per-machine near-miss summary (summary.json) and the halting-odds rows from the job's results.json."""
import json, sys, re, collections
sys.path.insert(0, '.')
from summ import parse
import armmap
res = json.load(open(sys.argv[1]))
out = {}
for m, v in sorted(res.items(), key=lambda x: x[1]['id']):
    b = v['id']; line = v['final'] or v['last_prog']
    kind, n, hist, first = parse(line)
    arms = armmap.arms(b + '.lean')
    samp = collections.Counter()
    if v.get('samp'):
        for d, vals, c in re.findall(r'\(\[(\d+), ([\d, ]*)\], (\d+)\)', v['samp']):
            vs = [int(x) for x in vals.split(', ')]
            samp[(int(d), vs[0], tuple(vs[1:]))] += int(c)
    tot = collections.Counter()
    for o, dd in hist.items():
        for k, c in dd.items(): tot[k] += c
    small = sorted(k for k in tot if k < 63)
    dmin = small[0] if small else None
    octs = sorted(hist); top = octs[-1]
    late = [o for o in octs if o >= top - 3]
    late_min = min([k for o in late for k in hist[o] if k < 63], default=None)
    late_cnt = sum(hist[o].get(dmin, 0) for o in late) if dmin is not None else 0
    lastoct = {d: max([o for o in octs if hist[o].get(d)], default=None) for d in (1, 2, 3)}
    if kind == 'HALT': cls = 'halt'
    elif dmin is None: cls = 'no-approach'
    elif late_min == dmin and late_cnt >= 100: cls = 'blocked'
    elif late_min is None or late_min > dmin or late_cnt < 10: cls = 'receding'
    else: cls = 'sparse'
    near = []
    for (d, a, vals), c in sorted(samp.items(), key=lambda x: (x[0][0], -x[1])):
        near.append({'d': d, 'arm': a, 'values': list(vals), 'count': c})
    out[m] = {'id': b, 'result': kind, 'macro_steps': n, 'class': cls, 'halting_arms': arms,
              'count_by_distance': {str(k): tot[k] for k in small[:8]}, 'first_step_at_distance': {str(d): first[d] for d in small[:8]},
              'last_octave_at_distance': {str(k): v_ for k, v_ in lastoct.items()},
              'nearest_states': near[:10], 'seconds': v['seconds']}
json.dump(out, open('summary.json', 'w'), indent=1, ensure_ascii=False)
print(collections.Counter(x['class'] for x in out.values()))
