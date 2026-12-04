import json, sys, collections, math
from tnf import tnf
# usage: analyze.py res.json tuse.txt BB6_holdouts_608.txt
res = json.load(open(sys.argv[1]))
TUSE = sys.argv[2] if len(sys.argv) > 2 else 'tuse.txt'
LIST608 = sys.argv[3] if len(sys.argv) > 3 else 'BB6_holdouts_608.txt'
use = {}; cur = None
for l in open(TUSE):
    if l.startswith('#'): cur = l[1:].strip(); use[cur] = {}; continue
    k, c, f, la = l.split(); use[cur][k] = (int(c), int(f), int(la))
H608 = {}
for l in open(LIST608):
    if l.strip(): i, m = l.split(); H608[m] = i
OPEN = set(res)
def mut(m, k):
    q, r = 'ABCDEF'.index(k[0]), int(k[1]); T = m.split('_'); T[q] = T[q][:3*r] + k[3:] + T[q][3*r+3:]
    return '_'.join(T)
def ucls(u, total):
    c, f, la = u
    if c == 0: return 'never'
    if la < 1000000: return 'transient'
    return 'rare' if c / total < 1e-4 else 'bulk'
def cls(v): return 'H' if v[0] == 'H' else ('O' if v == 'O' else 'N')
out = {'machines': {}, 'pairs': [], 'halters': [], 'rare_proofs': []}
tot = collections.Counter(); by = collections.Counter(); bucket = collections.defaultdict(collections.Counter)
for m, d in res.items():
    halt_slots = {f'{"ABCDEF"[q]}{r}' for q, t in enumerate(m.split('_')) for r in range(2) if t[3*r] == '-'}
    U = use[m]; total = sum(u[0] for u in U.values())
    per = {}
    for k, v in d.items():
        s = k[:2]
        if s in halt_slots: continue
        c = cls(v); tot[c] += 1; by[v if c == 'N' else c] += 1
        per.setdefault(s, collections.Counter())[c] += 1
        share = U[s][0] / total if total else 0
        b = ucls(U[s], total)
        bucket[b][c] += 1
        mm = mut(m, k)
        if c == 'O':
            t = tnf(mm)
            if t in H608: out['pairs'].append({'machine': m, 'mutation': k, 'neighbour': t, 'id': H608[t], 'neighbour_open': t in OPEN})
        if c == 'H': out['halters'].append({'machine': m, 'mutation': k, 'steps': int(v[1:]), 'mutant': mm})
        if c == 'N' and v not in ('N:tcyc', 'N:bkr', 'N:tcyc8') and share < 1e-3:
            out['rare_proofs'].append({'machine': m, 'mutation': k, 'by': v, 'share': share, 'first_use': U[s][1], 'mutant': mm})
    nO = sum(p['O'] for p in per.values()); n = sum(sum(p.values()) for p in per.values())
    out['machines'][m] = {'open': nO, 'n': n, 'halt': sum(p['H'] for p in per.values()),
        'per': {s: [p['H'], p['N'], p['O'], U[s][0], U[s][1], U[s][2], ucls(U[s], total)] for s, p in sorted(per.items())}}
out['halters'].sort(key=lambda x: -x['steps'])
out['totals'] = dict(tot); out['by_decider'] = dict(by); out['by_usage'] = {b: dict(c) for b, c in bucket.items()}
json.dump(out, open('summary.json', 'w'), indent=0)
print(tot, by.most_common(), sep='\n')
for b in ['never', 'transient', 'rare', 'bulk']:
    c = bucket[b]; n = sum(c.values()) or 1; print(b, dict(c), 'open %.1f%%' % (100 * c['O'] / n))
print('pairs', len(out['pairs']), 'halters', len(out['halters']), 'rare proofs', len(out['rare_proofs']))
print('top halters', [(h['mutant'], h['steps']) for h in out['halters'][:10]])
