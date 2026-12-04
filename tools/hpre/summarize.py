"""Collect results/ into summary.json and print the growth classes used in README.md."""
import json, glob, os
from allmodels import MODELS
HERE = os.path.dirname(os.path.abspath(__file__)); RD = os.path.join(HERE, 'results')
ab = json.load(open(os.path.join(RD, 'absgrid.json'))) if os.path.exists(os.path.join(RD, 'absgrid.json')) else {}
out = {}
for M in MODELS:
    nm = M['name']; r = {}
    f = os.path.join(RD, nm + '.json')
    if os.path.exists(f):
        h = json.load(open(f)); bw = h['backward']; cl = h['closure']
        pcs = bw.get('pieces') or []
        pf = os.path.join(RD, nm + '.progress.json')
        if (not pcs or 'timeout' in bw) and os.path.exists(pf):
            pr = json.load(open(pf))
            if len(pr['pieces']) > len(pcs): pcs = pr['pieces']
        r['exact'] = {'k': len(pcs), 'pieces': pcs, 'fixpoint': bw.get('fixpoint_at'),
                      'stop': bw.get('stopped') or ('step timeout (150 s)' if 'timeout' in bw else None)}
        r['closure'] = 'timeout' if 'timeout' in cl else {'exact': cl.get('closure_exact'), 'forward_meets_halt': cl.get('forward_meets_target'),
                                                          'start_in_backward_closure': cl.get('start_in_backward_overapprox')}
        if len(pcs) >= 4:
            g = (pcs[-1] / max(pcs[-4], 1)) ** (1 / 3)
            r['growth_per_step'] = round(g, 3)
            r['growth_class'] = 'exponential' if g >= 1.25 else 'polynomial'
    wf = os.path.join(RD, nm + '.widen.json')
    if os.path.exists(wf):
        w = json.load(open(wf)); r['widened'] = {k: v for k, v in w.items() if k not in ('invariant', 'B')}
    if nm in ab:
        c = {}
        for x in ab[nm]: c[x['result'].split(' ')[0]] = c.get(x['result'].split(' ')[0], 0) + 1
        r['residue_cells'] = c
    out[nm] = r
json.dump(out, open(os.path.join(HERE, 'summary.json'), 'w'), indent=1)
for cls in ('exponential', 'polynomial', None):
    ms = [(n, v.get('growth_per_step'), v['exact']['k']) for n, v in out.items() if v.get('growth_class') == cls]
    print(cls, len(ms))
    for m in ms: print('   ', m)
print('closed by anything:', [n for n, v in out.items() if v.get('exact', {}).get('fixpoint') or v.get('widened', {}).get('fixpoint_at') or v.get('residue_cells', {}).get('CLOSED')])
