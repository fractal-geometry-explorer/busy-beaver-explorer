"""Near-misses of the halt (E1 transitions) per left-end visit, from a blockjump log (lines J/E1/T)."""
import sys, pickle, re
from collections import Counter
def lines(path):
    if path.endswith('.pkl'): return pickle.load(open(path, 'rb'))['log']
    return [l.rstrip('\n') for l in open(path)]
L = lines(sys.argv[1])
visits = []   # (t_end_of_jump, lo_after)
cur = {'t': 0, 'lo': None, 'e1': []}
rows = []
for l in L:
    if l.startswith('E1 '):
        m = re.match(r'E1 t=(\d+) fromleft=(\d+) (\S+)', l)
        if m: cur['e1'].append((int(m.group(1)), int(m.group(2)), m.group(3)))
    elif l.startswith('J '):
        m = re.match(r'J (\d+) t=(\d+) .* lo=(-?\d+) hi=(-?\d+)', l)
        rows.append(cur); cur = {'t': int(m.group(2)), 'lo': int(m.group(3)), 'hi': int(m.group(4)), 'e1': []}
rows.append(cur)
ctx = Counter(); depth = Counter(); n = 0
for r in rows:
    for t, fl, c in r['e1']:
        n += 1; ctx[c[c.index('[') - 4:c.index('[') + 6]] += 1
print('E1 total', n, 'segments', len(rows))
print('contexts (4 cells before, E cell, 5 after):')
for c, k in ctx.most_common(12): print(' ', k, c)
print('per segment: t_start, cells, #E1, distances from the left end')
for r in rows:
    if r['e1']: print('%.3e' % r['t'] if r['t'] else '0', len(r['e1']), [fl for _, fl, _ in r['e1']])
