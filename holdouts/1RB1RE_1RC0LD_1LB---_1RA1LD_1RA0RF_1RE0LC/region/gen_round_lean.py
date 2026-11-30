"""Write lean/RoundCert.lean: the certificate of the round lemma for the Lean check in lean/Round.lean.
Pair-level two-stack abstraction as in roundsafe.py (m = 3): the post* automaton of the right side W, with
epsilon edges removed, and one control per (state, form, window of the top 3 pairs of L).  Before writing, the
same check as Lean's `check` is run here.  usage: python3 gen_round_lean.py > ../lean/RoundCert.lean"""
import sys, os, re, collections, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
tab = open(os.path.join(HERE, '..', 'c', 'tab.h')).read()
def arr(name):
    body = tab[tab.index(name):]; body = body[body.index('={') + 2:body.index('};')]
    nums = list(map(int, re.findall(r'-?\d+', body)))
    return [[nums[(s * 4 + x) * 4:(s * 4 + x) * 4 + 4] for x in range(4)] for s in range(6)]
RR, LL = arr('RR'), arr('LL')
m = 3
BITS = (0, 1)
B_, D_, E_ = 1, 3, 4
def popL(w): return w[-1], [(b,) + w[:-1] for b in BITS]       # window: tuple, last = top
def pushL(w, s): return (w + (s,))[1:]
G = [0, 1, 2, 3, 'Z']
rules = collections.defaultdict(list)
bad = []
for w in itertools.product(range(4), repeat=m):
    for st in (B_, D_, E_):
        for g in G:
            top, ws = popL(w)
            t = LL[st][top]
            for w2 in ws:
                if t[0] < 0 or 'ABCDEF'[t[2]] not in 'BDE': rules[((st, '<', w), g)].append(('BAD', None)); continue
                if t[1]: rules[((st, '<', w), g)].append(((t[2], '>', pushL(w2, t[0])), (g,)))
                else: rules[((st, '<', w), g)].append(((t[2], '<', w2), (t[0], g)))
            if st == E_ and g == 'Z': rules[((st, '>', w), g)].append(('END', None)); continue
            x = 3 if g == 'Z' else g; t = RR[st][x]; keep = ('Z',) if g == 'Z' else ()
            if t[0] < 0 or 'ABCDEF'[t[2]] not in 'BDE': rules[((st, '>', w), g)].append(('BAD', None)); continue
            if t[1]: rules[((st, '>', w), g)].append(((t[2], '>', pushL(w, t[0])), keep))
            else: rules[((st, '>', w), g)].append(((t[2], '<', w), (t[0],) + keep))
FIN = 'F'
init = [('i1', 2, 'i2'), ('i2', 2, 'i3'), ('i3', 3, 'i4'), ('i4', 1, 'i1'), ('i4', 1, 'r1'), ('r1', 0, 'r2'), ('r2', 'Z', FIN)]
starts = [((D_, '>', w), 1, 'i1') for w in itertools.product(BITS, repeat=m)]
rel = set(init); out = collections.defaultdict(set); eps = collections.defaultdict(set)
for (p, g, q) in init: out[p].add((g, q))
work = list(starts); events = collections.Counter()
while work:
    t = work.pop()
    if t in rel: continue
    rel.add(t); p, g, q = t
    if g is None:
        eps[q].add(p)
        for (g2, q2) in list(out[q]): work.append((p, g2, q2))
        continue
    out[p].add((g, q))
    for pe in list(eps[p]): work.append((pe, g, q))
    if not (isinstance(p, tuple) and p[0] in (B_, D_, E_)): continue
    for (p2, wd) in rules[(p, g)]:
        if p2 in ('BAD', 'END'): events[p2] += 1; continue
        if len(wd) == 0: work.append((p2, None, q))
        elif len(wd) == 1: work.append((p2, wd[0], q))
        else:
            mid = ('mid', p2, wd[0]); work.append((p2, wd[0], mid))
            t2 = (mid, wd[1], q)
            if t2 not in rel:
                rel.add(t2); out[mid].add((wd[1], q))
                for pe in list(eps[mid]): work.append((pe, wd[1], q))
assert events['BAD'] == 0, events
# ---- epsilon-free NFA: node n accepts W (a list of pairs, then blank) ----
epsout = collections.defaultdict(set)
for (p, g, q) in rel:
    if g is None: epsout[p].add(q)
def ec(p):
    seen = {p}; stk = [p]
    while stk:
        x = stk.pop()
        for q in epsout[x]:
            if q not in seen: seen.add(q); stk.append(q)
    return seen
nodes = sorted({p for (p, g, q) in rel} | {q for (p, g, q) in rel}, key=repr)
nodes = [n for n in nodes if n != FIN]
idx = {n: i for i, n in enumerate(nodes)}
edges = set(); acc = set()
for n in nodes:
    for x in ec(n):
        for (g, q) in out[x]:
            if g == 'Z':
                if q == FIN: acc.add(idx[n])
            else: edges.add((idx[n], g, idx[q]))
# blank on the right is also the pair b followed by blank: nothing to add (Lean reads [] as b then [])
ctls = sorted({n for n in nodes if isinstance(n, tuple) and n[0] in (B_, D_, E_)}, key=repr)
key = {(c[0], c[1], c[2]): idx[c] for c in ctls}
E_out = collections.defaultdict(set)
for (a, g, b) in edges: E_out[a].add((g, b))
# ---- the same check as Lean's `check` (Round.lean) ----
def covers(q1, q):   # every edge of q is an edge of q1, and acc q -> acc q1
    return all((g, b) in E_out[q1] for (g, b) in E_out[q]) and (q not in acc or q1 in acc)
def opts(q):          # ways W can start: (pair read, node for the rest or None = rest is [])
    return [(g, b) for (g, b) in E_out[q]] + ([(3, None)] if q in acc else [])
def rest_ok(q1, b):   # Lang q1 accepts what node b accepts (b None: the empty rest)
    return (q1 in acc) if b is None else covers(q1, b)
def pushed_ok(q1, p, b):  # Lang q1 accepts p :: (what b accepts)
    return any(g == p and rest_ok(t, b) for (g, t) in E_out[q1])
def lw(w): return tuple(reversed(w))  # Lean window: top first
fails = []
for c in ctls:
    st, form, w = c; q = idx[c]
    if any(x > 1 for x in w): fails.append(('window', c))
    if form == '>':
        for (g, b) in opts(q):
            if st == E_ and b is None and g == 3: continue      # round end (W = [])
            t = RR[st][g]
            if t[0] < 0 or 'ABCDEF'[t[2]] not in 'BDE': fails.append(('halt/odd', c, g)); continue
            if t[1]:
                if t[0] > 1: fails.append(('nonbit', c)); continue
                k = (t[2], '>', pushL(w, t[0]))
                if k not in key or not rest_ok(key[k], b): fails.append(('R1', c, g)); continue
            else:
                k = (t[2], '<', w)
                if k not in key or not pushed_ok(key[k], t[0], b): fails.append(('R0', c, g)); continue
    else:
        t = LL[st][w[-1]]
        if t[0] < 0 or 'ABCDEF'[t[2]] not in 'BDE': fails.append(('halt/odd', c)); continue
        if t[1]:
            if t[0] > 1: fails.append(('nonbit', c)); continue
            k = (t[2], '>', w[:-1] + (t[0],))
            if k not in key or not covers(key[k], q): fails.append(('L1', c)); continue
        else:
            for x in BITS:
                k = (t[2], '<', (x,) + w[:-1])
                if k not in key or not all(pushed_ok(key[k], t[0], b) for (g, b) in [(None, q)]): pass
                # pushed p onto W whose language is node q: need edge (k, p, t') with covers t' q
                if k not in key or not any(g == t[0] and covers(tt, q) for (g, tt) in E_out[key[k]]):
                    fails.append(('L0', c, x))
for w in itertools.product(BITS, repeat=m):
    k = (D_, '>', w)
    if k not in key or (1, idx['i1']) not in E_out[key[k]]: fails.append(('start', w))
print(f'-- {len(ctls)} controls, {len(nodes)} nodes, {len(edges)} edges, {len(acc)} accepting; check: '
      f'{"OK" if not fails else fails[:5]}', file=sys.stderr)
if fails: sys.exit(1)
P = ['z', 'o', 'a', 'b']; S = 'ABCDEF'
print('import Round\n')
print('/-! Certificate of the round lemma, written by `region/gen_round_lean.py` (do not edit). -/\n')
print('namespace H151599.Round\n\nopen TM\n')
print('/-- The controls: (state, reads right?, window of the top 3 pairs of the left side, top first, node). -/')
print('def ctls : List (St × Bool × List P × Nat) := [')
print(',\n'.join(f'  (.{S[c[0]]}, {"true" if c[1] == ">" else "false"}, [{", ".join("." + P[x] for x in lw(c[2]))}], {idx[c]})' for c in ctls))
print(']\n')
print('/-- The automaton of the words right of the head. -/')
print('def nfa : Auto := ⟨[')
el = sorted(edges)
print(',\n'.join('  ' + ', '.join(f'({a}, .{P[g]}, {b})' for (a, g, b) in el[i:i + 8]) for i in range(0, len(el), 8)))
print(f'], [{", ".join(map(str, sorted(acc)))}]⟩\n')
print('/-- Nodes of the block: `blk1 -a-> blk2 -a-> blk3 -b-> blk4`, `blk4 -o-> blk1`, `blk4 -o-> endo -z-> endz` (accepting). -/')
print(f'def blk1 : Nat := {idx["i1"]}\ndef blk4 : Nat := {idx["i4"]}\ndef endo : Nat := {idx["r1"]}\ndef endz : Nat := {idx["r2"]}')
print(f'def blk2 : Nat := {idx["i2"]}\ndef blk3 : Nat := {idx["i3"]}\n')
print('/-- The certificate passes the check, evaluated by the kernel. -/')
print('theorem cert_check : check nfa ctls = true := by decide +kernel\n')
print('end H151599.Round')
