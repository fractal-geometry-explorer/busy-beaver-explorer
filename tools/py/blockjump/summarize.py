"""Turn a sweep's results.json into sweep.tsv (one line per machine, no tapes) and the table in SWEEP.md.
    python3 summarize.py results.json [jumpcert.jsonl]"""
import sys, json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..', '..', '..', 'holdouts')
R = json.load(open(sys.argv[1]))
A = {}
for r in json.load(open(os.path.join(ROOT, 'accel_runs.json')))['runs']:
    A[r['machine']] = max(A.get(r['machine'], 0), r.get('log10', 0))
def grp(m):
    f = os.path.join(ROOT, m, 'status.json')
    return json.load(open(f)).get('group', '') if os.path.exists(f) else ''
lg = lambda t: math.log10(t) if t > 0 else 0.0
with open(os.path.join(HERE, 'sweep.tsv'), 'w') as f:
    f.write('machine\tlog10_steps\tjumps\tlog10_largest_jump\trounds_without_jump\tdirect_rounds\tend\n')
    for m, r in sorted(R.items(), key=lambda x: -x[1]['t']):
        f.write('%s\t%.2f\t%d\t%.2f\t%d\t%d\t%s\n' % (m, lg(r['t']), r['jumps'], lg(r['maxjump']), r['nojump'], r['rounds'], r['end']))
rows = []
for m, r in sorted(R.items(), key=lambda x: -x[1]['t']):
    if r['t'] < 1e9: continue
    a = A.get(m)
    rows.append('| `%s` | %s | %.1f | %d | %.1f | %s |' % (m, grp(m), lg(r['t']), r['jumps'], lg(r['maxjump']), '%.1f' % a if a else ''))
print('\n'.join(rows))
