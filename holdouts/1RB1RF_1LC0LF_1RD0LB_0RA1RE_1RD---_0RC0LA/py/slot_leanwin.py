"""Near-window closure for the Lean `pass` (lean/Pass.lean: frame = end e + groups, nearest first), transcribed
exactly. State = (e, K nearest groups). A carry passing the whole window stops beyond it at a C-turn (window -> Rs)
or at an E-turn on a deep 2.1 (last window group -> MRs(.,3)); groups pushed beyond the window must lie in D.
Seeds: the near windows of the real run's B-right frames (a file named ...bright.txt from
`tools/c/tmrun M 3000000000 at B R 1000000000`) or a seed file (slot_leanwin_seeds.txt). usage: slot_leanwin.py K SRC.
The closure for K = 3 is the list R of lean/NearEnd.lean."""
import sys, collections
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

K = int(sys.argv[1])
D = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3)}
def isPass(g): return g[0] >= 1 and g[1] >= 2 and g[1] % 3 != 1
def Rs(g):
    p, q = g
    return [(2,1)]*(q//3-1)+[(2,p+1)] if q % 3 == 0 else [(2,1)]*(q//3)+[(2,p)]
def MRs(g, P):
    p, q = g
    return [(2,1)]*(q//3-1)+[(P,p+3)] if q % 3 == 0 else [(2,1)]*(q//3)+[(P,p+2)]
def newEnd(e, gs): return (3, gs) if e == 1 else (1, [(2, e-1)] + gs)
def mEnd(e): return 2 if e == 1 else e + 1
def turn(rest):
    if not rest: return ('E', 1, [])
    p, q = rest[0]
    if p >= 2 and q == 1: return ('E', p + 1, rest[1:])
    if p >= 2 and q >= 4 and q % 3 == 1: return ('C', [(2,1)]*((q-4)//3) + [(p+1,3)] + rest[1:])
    return None
def pass_(e, gs):
    if e == 0: return None
    i = 0
    while i < len(gs) and isPass(gs[i]): i += 1
    pre, rest = gs[:i], gs[i:]
    t = turn(rest)
    if t is None: return None
    if t[0] == 'C': return newEnd(e, [x for g in pre for x in Rs(g)] + t[1])
    _, P, r = t
    if not pre: return (1, [(P, mEnd(e))] + r)
    return newEnd(e, [x for g in pre[:-1] for x in Rs(g)] + MRs(pre[-1], P) + r)
def succ(st):
    e, win = st; near = list(win); i = 0
    while i < len(near) and isPass(near[i]): i += 1
    if i < len(near):
        r = pass_(e, near); return [r] if r else [None]
    a = newEnd(e, [x for g in near for x in Rs(g)])
    b = newEnd(e, [x for g in near[:-1] for x in Rs(g)] + MRs(near[-1], 3))
    return [a, b]
def cells(tokens):
    out = []
    for t in tokens:
        if '>' in t: break
        if '^' in t: c, k = t.split('^'); out.append(c * int(k))
        else: out.append(t)
    return ''.join(out)
seeds = set()
if sys.argv[2].endswith('bright.txt'):
    from group_pass import groups as pg
    for line in open(sys.argv[2]):
        if not line[:1].isdigit(): continue
        s = cells(line.split()[1:]); lead = len(s) - len(s.lstrip('1'))
        if lead % 2: s = '0' + s
        g = pg(s)
        if not g or g[-1][1] != 0: continue
        e = g[-1][0]; gs = list(reversed(g[:-1]))    # nearest first
        if len(gs) > K + 6 and set(gs[:K]) <= D | {(2, 4), (3, 3), (3, 6), (3, 2)}: seeds.add((e, tuple(gs[:K])))
    open('slot_leanwin_seeds_K%d.txt' % K, 'w').write('\n'.join('%d|%s' % (e, ' '.join('%d.%d' % x for x in w)) for e, w in seeds) + '\n')
else:
    for line in open(sys.argv[2]):
        if '|' in line:
            e, w = line.strip().split('|'); seeds.add((int(e), tuple(tuple(map(int, x.split('.'))) for x in w.split())))
print('seeds', len(seeds), 'with a non-D group in the window:', sum(1 for e, w in seeds if not set(w) <= D))
seen = set(); todo = list(seeds); pushed = collections.Counter(); ev = collections.Counter(); bad = []
while todo:
    st = todo.pop()
    if st in seen: continue
    seen.add(st)
    for r in succ(st):
        if r is None: ev['pass undefined'] += 1; bad.append(st); continue
        e2, gs = r
        for x in gs[K:]:
            pushed[x] += 1
            if x not in D: ev['pushed %d.%d' % x] += 1; bad.append(st)
        if e2 > 20: ev['e>20'] += 1; continue
        ns = (e2, tuple(gs[:K]))
        if ns not in seen: todo.append(ns)
open('slot_leanwin_R_K%d.txt' % K, 'w').write('\n'.join('%d|%s' % (e, ' '.join('%d.%d' % x for x in w)) for e, w in sorted(seen)) + '\n')
print('states', len(seen), 'ends e seen', sorted({s[0] for s in seen}))
print('pushed:', {'%d.%d' % g: n for g, n in sorted(pushed.items())})
print('events:', dict(ev)); print('bad samples:', bad[:6])
