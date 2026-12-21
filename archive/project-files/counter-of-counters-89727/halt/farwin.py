"""Far-window closure (exact pass core, coarse neighbour). State = the K farthest groups (far-first). Event = a carry
that passes every nearer group and enters the window. Inside the window the proved core is applied exactly; when an
E-turn fires at the nearest window group, the group just outside is any passing group of the alphabet A (sound
over-approximation). Checks: at every overflow of the window (all pass, leftmost 1.q with q%3==1) the slot group.
usage: farwin.py K SEEDFILE   (SEEDFILE: lines of far-first windows)"""
import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
K = int(sys.argv[1])
def P(s):
    out = []
    for x in s.split():
        if x.startswith('W'): out += [(2, 2)] * int(x[1:])
        else: out.append(tuple(map(int, x.split('.'))))
    return tuple(out)
F = lambda w: ' '.join('%d.%d' % g for g in w)
seeds = [P(l) for l in open(sys.argv[2]) if l.strip()]
# alphabet closure
A = set(g for w in seeds for g in w)
while True:
    new = set()
    for g in A:
        if G.isPass(g):
            new |= set(G.Rs(g))
            for e in A:
                if e[0] >= 2 and e[1] == 1: new |= set(G.MRs(g, e[0] + 1))
            new |= set(G.MRs(g, 1))
        p, q = g
        if p >= 2 and q >= 4 and q % 3 == 1: new |= {(2, 1), (p + 1, 3)}
    if new <= A: break
    A |= new
Apass = sorted(g for g in A if G.isPass(g))
print('alphabet', len(A), sorted(A)); sys.stdout.flush()
def step(w):
    """w far-first. returns list of (kind, newwindow)"""
    near = list(reversed(w)); i = 0
    while i < len(near) and G.isPass(near[i]): i += 1
    pre, rest = near[:i], near[i:]
    if not rest:   # whole window passes: E with P=1 at the far end
        out = [x for g in pre[:-1] for x in G.Rs(g)] + G.MRs(pre[-1], 1)
        return [('ok', tuple(reversed(out))[:K])]
    p, q = rest[0]
    if p == 1 and q % 3 == 1 and len(rest) == 1: return [('overflow', None)]
    if p >= 2 and q == 1:
        r = rest[1:]
        if pre: outs = [[x for g in pre[:-1] for x in G.Rs(g)] + G.MRs(pre[-1], p + 1) + r]
        else: outs = [G.MRs(g, p + 1) + r for g in Apass]
        return [('ok', tuple(reversed(o))[:K]) for o in outs]
    if p >= 2 and q >= 4 and q % 3 == 1:
        out = [x for g in pre for x in G.Rs(g)] + [(2, 1)] * ((q - 4) // 3) + [(p + 1, 3)] + rest[1:]
        return [('ok', tuple(reversed(out))[:K])]
    return [('stuck', None)]
seen = set(); todo = [s[:K] for s in seeds]; slots = collections.Counter(); bad = []; stuck = collections.Counter()
par = {}
for s in todo: par[s] = None
while todo:
    w = todo.pop(); 
    if w in seen: continue
    seen.add(w)
    for kind, nw in step(w):
        if kind == 'overflow':
            slot = w[1] if len(w) > 1 else None; slots[slot] += 1
            if slot not in ((2, 5), (2, 6)): bad.append(w)
        elif kind == 'stuck': stuck[F(w)] += 1
        elif nw not in seen:
            if nw not in par: par[nw] = w
            todo.append(nw)
    if len(seen) > 2000000: print('cap'); break
print('states', len(seen), 'overflow slots', {('%d.%d' % s if s else None): n for s, n in slots.items()})
print('stuck', len(stuck), list(stuck)[:5])
print('bad overflows', len(bad))
for b in bad[:10]:
    ch = []; x = b
    while x is not None: ch.append(F(x)); x = par[x]
    print('  ', ' <- '.join(ch[:12]))
