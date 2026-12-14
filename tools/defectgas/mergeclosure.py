# Is there a closed set of merging-pair neighbourhoods?  Reads mergetable.py output (JSON lines) and prints
# (1) the interior merges as a compact table: step, arrival state, head cell, the outcome in each phase of the travel
#     rhythm (real phase marked *), and the defects (doubled cells) within 64 cells on each side of the pair;
# (2) how many distinct (state, head cell, defects within k cells on each side) the run produced, by decade of steps;
# (3) for the dangerous configuration (pair plus a 0 under the head) in the turning phase, whether the defects within
#     k cells fix the outcome (windows with two different outcomes = conflicts).
# usage: python3 mergeclosure.py rows.jsonl
import json, sys, math
from collections import defaultdict
def defects(s, k):
    # maximal runs of equal cells (length >= 2) starting within k cells; a run of 8 or more 0s is the blank end
    out = []; i = 0
    while i < min(k, len(s)-1):
        j = i
        while j+1 < len(s) and s[j+1] == s[i]: j += 1
        if j > i:
            if s[i] == '0' and j-i+1 >= 8: out.append((i, 'blank')); break
            out.append((i, s[i]*(j-i+1)))
        i = j+1
    return tuple(out)
def fmt(d): return ' '.join(f'{i}:{w}' for i, w in d) or '-'
def res(r):
    o = r['out']
    if o == 'return': o = 'returns ' + r['state'] + (' HALTS' if r['halts'] else ' safe')
    if o == 'HALT_EARLY': o = 'HALTS'
    return o
rows = [json.loads(l) for l in open(sys.argv[1])]
by = defaultdict(list)
for r in rows: by[r['step']].append(r)
print('# step  arrival(state, head cell)  outcome per phase (* = real)  |  fast-side defects  |  slow-side defects (offset from the pair, within 64)')
for st, rs in sorted(by.items()):
    real = [r for r in rs if r['isreal']][0]
    ph = ', '.join(f"{r['phase']}{'*' if r['isreal'] else ''}{'' if r['inrhythm'] else '(off-rhythm)'}: {res(r)}" for r in rs)
    print(f"{st} {real['real']} [{real['fast'][0]}]  {ph}  |  {fmt(defects(real['fast'], 64))}  |  {fmt(defects(real['slow'], 64))}")
real = [r for r in rows if r['isreal']]
print('\n# distinct neighbourhoods (state, head cell, defects within k on both sides); new ones by decade of steps')
for k in (8, 16, 32, 64, 128):
    first = {}
    for r in real: first.setdefault((r['real'], r['fast'][0], defects(r['fast'], k), defects(r['slow'], k)), r['step'])
    dec = defaultdict(int)
    for s in first.values(): dec[f'1e{int(math.log10(max(s, 1)))}'] += 1
    print(f'k={k}: {len(first)} of {len(real)}  new by decade {dict(sorted(dec.items(), key=lambda x: int(x[0][2:])))}')
print('\n# turning phase at the dangerous configuration: do the defects within k cells fix the outcome?')
for k in (8, 16, 32, 64):
    out = defaultdict(set)
    for r in rows:
        if r['fast'][0] != '0' or not r['inrhythm']: continue
        out[(r['phase'], defects(r['fast'], k))].add(res(r))
    print(f'k={k}: {len(out)} windows, {sum(len(v) > 1 for v in out.values())} with two outcomes')
