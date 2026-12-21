"""Near-window closure. State = (K nearest groups, Y) with Y normal ((01)^k blank). One pass: the proved core on the
window; if the carry passes the whole window it stops beyond, either at a C-turn (window -> Rs) or at an E-turn on a
deep 2.1 (last window group -> MRs(.,3)); then the near-end step (end_transition) on the result. Groups pushed out
of the window (to the deep body) are recorded: the invariant is that they all lie in D. usage: nearwin.py K SEEDS"""
import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted, TouchContext
K = int(sys.argv[1])
D = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3)}
def P(s):
    out = []
    for x in s.split():
        if x.startswith('W'): out += [(2, 2)] * int(x[1:])
        else: out.append(tuple(map(int, x.split('.'))))
    return tuple(out)
def Ytok(s): k = (len(s) - 1) // 2; return k
def Yof(k): return [0, 1] * k + [Blank()]
F = lambda w: ' '.join('%d.%d' % g for g in w)
seeds = set()
for line in open(sys.argv[2]):
    if '|' not in line: continue
    a, b = line.strip().split('|')
    if not all(c in '01_' for c in b) or not b.endswith('_'): continue
    w = P(a)
    if len(w) >= K and ('ALL' in sys.argv or set(w[:K]) <= D): seeds.add((w[:K], Ytok(b)))
def et_window(gs, Y):
    # end_transition but raise if it needs more than the known groups
    w = 2
    while True:
        win = gs[:w]
        reading = G.gcells(list(reversed(win))) + [0, 1, 0]
        try:
            ng, Y2, st = G.local(reading, 2, Y, ctxleft=True); return ng + gs[len(win):], Y2
        except TouchContext as e:
            if str(e) == 'L' and w < len(gs): w *= 2; continue
            raise
def succ(state):
    win, k = state; Y = Yof(k); near = list(win)
    i = 0
    while i < len(near) and G.isPass(near[i]): i += 1
    outs = []
    if i < len(near):
        r = G.core(near)          # stop inside the window: exact
        if r[0] == 'ok': outs.append(r[1])
        elif r[0] == 'Eend': outs.append(('Eend', r[1], r[2]))
        else: return [('stuck', r[0])]
    else:
        outs.append([x for g in near for x in G.Rs(g)])                             # C-turn beyond
        outs.append([x for g in near[:-1] for x in G.Rs(g)] + G.MRs(near[-1], 3))   # E-turn at a deep 2.1
    res = []
    for o in outs:
        try:
            if isinstance(o, tuple):
                _, Pp, rr = o; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * Pp + [1, 1, 1]
                ng, Y2, st = G.local(reading, 4, Y, ctxleft=True); gs = ng + list(rr[2:])
            else: gs, Y2 = et_window(o, Y)
        except Halted: res.append(('HALT', None)); continue
        except Exception as e: res.append(('err ' + type(e).__name__, None)); continue
        ys = G.ystr(Y2)
        if not (ys.endswith('_') and ys[:-1] == '01' * (len(ys[:-1]) // 2)): res.append(('Y not normal ' + ys, None)); continue
        res.append(('ok', (tuple(gs[:K]), (len(ys) - 1) // 2, tuple(gs[K:]))))
    return res
seen = set(); todo = list(seeds); out_groups = collections.Counter(); events = collections.Counter(); bad = []
par = {s: None for s in seeds}
while todo and len(seen) < 300000:
    s = todo.pop()
    if s in seen: continue
    seen.add(s)
    for kind, v in succ(s):
        if kind != 'ok': events[kind] += 1; bad.append((kind, F(s[0]), s[1])); continue
        w, k, pushed = v
        for x in pushed:
            out_groups[x] += 1
            if x not in D: events['pushed %d.%d' % x] += 1; bad.append(('pushed %d.%d' % x, F(s[0]), s[1]))
        if k > 12: events['Y k>12'] += 1; continue
        ns = (w, k)
        if ns not in seen:
            par.setdefault(ns, s); todo.append(ns)
print('seeds', len(seeds), 'states', len(seen))
print('groups pushed into the body:', {('%d.%d' % g): n for g, n in sorted(out_groups.items())})
print('events:', dict(events))
for b in bad[:12]: print('  ', b)
def chain(st):
    out = []
    while st is not None: out.append('%s|%d' % (F(st[0]), st[1])); st = par.get(st)
    return ' <- '.join(out[:10])
roots = collections.Counter()
for kind, w, k in bad:
    st = (P(w), k)
    c = chain(st); roots[c.split(' <- ')[-1]] += 1
print('roots of bad states:', dict(roots.most_common(20)))
