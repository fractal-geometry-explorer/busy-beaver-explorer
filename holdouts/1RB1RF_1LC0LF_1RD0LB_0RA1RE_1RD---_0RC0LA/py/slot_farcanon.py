"""Far part with a canonical state: the far window is the far end up to and including the LAST group outside D
(everything nearer is D body). Exact Lean pass when a carry reaches the window, neighbour = any passing D group;
after each step the nearest D groups of the window are stripped (they are body). Seeds: real run frames
(/tmp/bright.txt) or exstart-style samples. usage: farcanon.py SRC [MAXLEN]"""
import sys, collections
def cells(tokens):
    out = []
    for t in tokens:
        if '>' in t: break
        if '^' in t: c, k = t.split('^'); out.append(c * int(k))
        else: out.append(t)
    return ''.join(out)
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from slot_farD import step, D, DP, F, P_
MAXLEN = int(sys.argv[2]) if len(sys.argv) > 2 else 12
def canon(fw_near_first):
    w = list(fw_near_first)
    while w and w[0] in D: w.pop(0)
    return tuple(w)
seeds = collections.Counter()
if sys.argv[1].endswith('bright.txt'):
    from group_pass import groups as pg
    for line in open(sys.argv[1]):
        if not line[:1].isdigit(): continue
        s = cells(line.split()[1:]); lead = len(s) - len(s.lstrip('1'))
        if lead % 2: s = '0' + s
        g = pg(s)
        if not g or g[-1][1] != 0: continue
        far = g[:-1]                       # far first
        if len(far) < 12: continue
        seeds[canon(list(reversed(far[:len(far) - 6])))] += 1   # ignore the 6 nearest (near-end invariant)
    open('slot_farcanon_seeds.txt', 'w').write('\n'.join(F(list(reversed(s))) for s in seeds) + '\n')
else:
    for l in open(sys.argv[1]):
        if l.strip(): seeds[canon(list(reversed(P_(l.strip()))))] += 1
print('seeds', len(seeds), 'max len', max(len(s) for s in seeds))
seen = set(); todo = list(seeds); slots = collections.Counter(); ev = collections.Counter()
while todo and len(seen) < 200000:
    fw = todo.pop()
    if fw in seen: continue
    seen.add(fw)
    for g in DP:
        a, b = step(list(fw), g)
        if a == 'overflow':
            slots['%d.%d' % b] += 1
            if b not in ((2, 5), (2, 6)): ev['BAD slot'] += 1
            continue
        if a == 'stuck': ev['stuck'] += 1; continue
        nb = canon(b)
        if len(nb) > MAXLEN: ev['too long'] += 1; continue
        if nb not in seen: todo.append(nb)
print('states', len(seen), 'lengths', collections.Counter(len(s) for s in seen))
print('slots', dict(slots)); print('events', dict(ev))
open('slot_RF_closure.txt', 'w').write('\n'.join(F(list(reversed(s))) for s in sorted(seen)) + '\n')
