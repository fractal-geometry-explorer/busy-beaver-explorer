"""Summarize the large-moduli grid (grid.py) and the orbit-residue screen (empres.py) into modscreen.json.
usage: python3 summarize_ms.py GRID.jsonl EMPRES.jsonl > modscreen.json"""
import json, sys, collections
grid = [json.loads(l) for l in open(sys.argv[1])]
emp = {json.loads(l)['name']: json.loads(l) for l in open(sys.argv[2])}
names = sorted(set(d['name'] for d in grid) | set(emp))
out = {}
for n in names:
    G = [d for d in grid if d['name'] == n]
    c = collections.Counter(d['res'] for d in G)
    meets = [d for d in G if d['res'] == 'meets']
    deepest = max(meets, key=lambda d: d['k'], default=None)
    big = sorted({d['spec'][2] for d in meets if d['spec'][3] == -1})
    rec = {'grid_runs': len(G), 'closed': c.get('CLOSED', 0), 'meets': c.get('meets', 0),
           'timeouts': c.get('time', 0) + c.get('hardtime', 0) + c.get('pieces', 0), 'errors': c.get('error', 0) + c.get('died', 0),
           'largest_modulus_meeting_halt': max(big) if big else None,
           'deepest_meet': {'k': deepest['k'], 'spec': deepest['spec']} if deepest else None}
    if n in emp:
        e = emp[n]; ks = [r['first_k'] for r in e['rows']]
        rec['orbit'] = {'map_steps': e['steps'], 'k_computed': e['k_computed'],
                        'never_met': [(r['T'], r['m']) for r in e['rows'] if r['first_k'] is None],
                        'max_first_k': max((k for k in ks if k is not None), default=None)}
    out[n] = rec
json.dump(out, sys.stdout, indent=1)
