"""Compact per-machine data for the mutation map page and the repository JSON."""
import json, sys
res = json.load(open(sys.argv[1])); summ = json.load(open('summary.json'))
use = {}; cur = None
for l in open(sys.argv[2] if len(sys.argv) > 2 else 'tuse.txt'):
    if l.startswith('#'): cur = l[1:].strip(); use[cur] = {}; continue
    k, c, f, la = l.split(); use[cur][k] = (int(c), int(f), int(la))
SYMS = [f'{w}{d}{s}' for w in '01' for d in 'LR' for s in 'ABCDEF']
def code(v):
    if v[0] == 'H': return 'h'
    if v == 'O': return 'o'
    if v in ('N:tcyc', 'N:tcyc8'): return 'c'
    if v == 'N:bkr': return 'b'
    if v.startswith('N:ng'): return 'g'
    if v.startswith('N:far'): return 'f'
    return '?'
out = {}
for m, d in res.items():
    U = use[m]; tot = sum(u[0] for u in U.values()); T = m.split('_'); slots = {}
    for q in range(6):
        for r in range(2):
            k = f'{"ABCDEF"[q]}{r}'; cur = T[q][3*r:3*r+3]
            if cur == '---': slots[k] = {'cls': 'halt'}; continue
            s = ''.join('.' if x == cur else code(d[f'{k}>{x}']) for x in SYMS)
            c, f, la = U[k]
            cls = 'never' if c == 0 else 'transient' if la < 1000000 else 'rare' if c / tot < 1e-4 else 'bulk'
            slots[k] = {'cls': cls, 'v': s, 'uses': c, 'first': f, 'last': la}
    out[m] = slots
out = {m: [[s['cls'][0]] + ([s['v'], s['uses'], s['first'], s['last']] if 'v' in s else []) for s in sl.values()] for m, sl in out.items()}
json.dump(out, open('mutation-map-data.json', 'w'), separators=(',', ':'))
top = [{'mutant': h['mutant'], 'from': h['machine'], 'mutation': h['mutation'], 'steps': h['steps']} for h in summ['halters'][:25]]
json.dump({'totals': summ['totals'], 'by_decider': summ['by_decider'], 'by_usage': summ['by_usage'], 'top_halters': top,
           'pairs': summ['pairs']}, open('mutation-map-summary.json', 'w'), indent=1)
