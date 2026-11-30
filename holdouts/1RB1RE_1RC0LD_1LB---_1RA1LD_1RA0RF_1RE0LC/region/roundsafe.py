"""usage: python3 roundsafe.py [m=3] [tab.h|-] [lang] [--k2]
Round lemma for 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC, by a pushdown abstraction of the pair machine.
Pair machine (c/tab.h, from py/pairs.py): pairs 0='01' 1='11' 2='10' 3='00'; head form '<X' reads the pair on its
left (top of L), 'X>' reads the pair on its right (top of W). L = everything left of the head, W = everything right.
Abstraction: control = (state, form, top m pairs of L); L below the window is arbitrary BITS (pairs 0 or 1)
(the region R is a word of bits); W is kept exactly as a pushdown stack over {0,1,2,3,Z}, Z = blank right end.
Start: '<D' with any window of bits and W in (1aab)^k 1 0 Z, k >= 1 (the tape right after sweep_left).
A round ends when 'E>' reads Z; exploration stops there (and we record whether L ends in 0011, i.e. k' >= 1).
Checked: only bits ever enter L (so the arbitrary-bits model of the forgotten part is exact), no halting entry and no state other than B, D, E is reachable before the round ends.
With --k2 the start has k >= 2, and the check reports whether a round can end with k' = 0.
Then the resulting automaton is re-checked for closure under every rule, independently of the saturation."""
import sys, re, collections, itertools
K2 = "--k2" in sys.argv
if K2: sys.argv.remove("--k2")
m = int(sys.argv[1]) if len(sys.argv) > 1 else 3
import os
tab = open(sys.argv[2] if len(sys.argv) > 2 and sys.argv[2] != '-' else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'c', 'tab.h')).read()
def arr(name):
    body = tab[tab.index(name):]; body = body[body.index('={') + 2:body.index('};')]
    nums = list(map(int, re.findall(r'-?\d+', body)))
    return [[nums[(s * 4 + x) * 4:(s * 4 + x) * 4 + 4] for x in range(4)] for s in range(6)]
RR, LL = arr('RR'), arr('LL')
S = 'ABCDEF'
def popL(w):  # w: tuple of pairs, last = top; returns (top, [windows after pop])
    top = w[-1]; rest = w[:-1]
    return top, [(b,) + rest for b in (0, 1)]
def pushL(w, s): return (w + (s,))[1:]
# control = (state, form, window); form '<' reads L, '>' reads W
rules = collections.defaultdict(list)   # ((ctl), g) -> [(ctl2, word)]  word top-first
G = [0, 1, 2, 3, 'Z']
bad = []
def apply(t, ctl, g):
    """t = table entry {pair, side, state, steps}; side 1: pair goes to L, head now 'X>'; 0: pair to W, head '<X'."""
    st, form, w = ctl
    if t[0] < 0: return 'HALT'
    if S[t[2]] not in 'BDE': return 'ODD'
    return t
windows = list(itertools.product(range(4), repeat=m))
for w in windows:
    for st in (1, 3, 4):
        for g in G:
            # '<X' form: reads L top (from window), W top g untouched (rule reads g and puts it back)
            top, ws = popL(w)
            t = LL[st][top]
            for w2 in ws:
                r = apply(t, (st, '<', w), g)
                if isinstance(r, str): rules[((st, '<', w), g)].append((r, None)); continue
                if r[1]: rules[((st, '<', w), g)].append(((r[2], '>', pushL(w2, r[0])), (g,)))
                else: rules[((st, '<', w), g)].append(((r[2], '<', w2), (r[0], g)))
            # 'X>' form: reads W top g
            x = 3 if g == 'Z' else g
            t = RR[st][x]
            keep = ('Z',) if g == 'Z' else ()
            if st == 4 and g == 'Z': rules[((st, '>', w), g)].append(('END', None)); continue
            r = apply(t, (st, '>', w), g)
            if isinstance(r, str): rules[((st, '>', w), g)].append((r, None)); continue
            if r[1]: rules[((st, '>', w), g)].append(((r[2], '>', pushL(w, r[0])), keep))
            else: rules[((st, '>', w), g)].append(((r[2], '<', w), (r[0],) + keep))
# initial automaton for W in (1aab)^+ 1 0 Z   (1='11'->1, a='10'->2, b='00'->3, 0='01'->0)
FIN = 'F'
init = [('i1', 2, 'i2'), ('i2', 2, 'i3'), ('i3', 3, 'i4'), ('i4', 1, 'i1'), ('i4', 1, 'r1'), ('r1', 0, 'r2'), ('r2', 'Z', FIN)]
first = 'i1'
if K2:   # --k2: blocks of at least 2 words, W in 1aab (1aab)^+ 1 0 Z
    init += [('h1', 2, 'h2'), ('h2', 2, 'h3'), ('h3', 3, 'h4'), ('h4', 1, 'i1')]; first = 'h1'
bitw = list(itertools.product((0, 1), repeat=m))
starts = [((3, '<', w), 1, first) for w in bitw]
rel = set(init); out = collections.defaultdict(set); eps = collections.defaultdict(set)
for (p, g, q) in init: out[p].add((g, q))
work = list(starts); events = collections.Counter(); k0 = set()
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
    if not isinstance(p, tuple) or p[0] not in (1, 3, 4): continue
    for (p2, wd) in rules[(p, g)]:
        if p2 in ('HALT', 'ODD'): events[p2] += 1; continue
        if p2 == 'END':
            events['round end'] += 1
            if p[2][-4:] != (0, 0, 1, 1): k0.add(p[2])
            continue
        if len(wd) == 0: work.append((p2, None, q))
        elif len(wd) == 1: work.append((p2, wd[0], q))
        else:
            mid = ('mid', p2, wd[0]); work.append((p2, wd[0], mid))
            t2 = (mid, wd[1], q)
            if t2 not in rel:
                rel.add(t2); out[mid].add((wd[1], q))
                for pe in list(eps[mid]): work.append((pe, wd[1], q))
nonbit = sum(1 for (p, g, q) in rel if isinstance(p, tuple) and p[0] in (1, 3, 4) and any(x > 1 for x in p[2]))
print(f'm={m}: {len(rel)} automaton transitions; transitions from controls whose window holds a or b: {nonbit}; events {dict(events)}; windows with k\'=0 possible: {len(k0)}')
# ---- independent closure check of the final automaton ----
T = collections.defaultdict(set)  # (p,g) -> {q}
E = collections.defaultdict(set)  # q -> {p} eps p->q
for (p, g, q) in rel:
    if g is None: E[q].add(p)
    else: T[(p, g)].add(q)
epsout = collections.defaultdict(set)
for (p, g, q) in rel:
    if g is None: epsout[p].add(q)
def ec(p):
    seen = {p}; st = [p]
    while st:
        x = st.pop()
        for q in epsout[x]:
            if q not in seen: seen.add(q); st.append(q)
    return seen
def reach(p, word):
    cur = ec(p)
    for g in word:
        nxt = set()
        for x in cur:
            for q in T[(x, g)]: nxt |= ec(q)
        cur = nxt
    return cur
ok = True
# initial configurations accepted
for (p, g, q) in starts:
    if first not in reach(p, (g,)): ok = False
# closure: for every accepted step p -g-> q (through eps first) and every rule, p2 -word-> q
for (p, g, q) in list(rel):
    if g is None or not isinstance(p, tuple) or p[0] not in (1, 3, 4): continue
    for (p2, wd) in rules[(p, g)]:
        if p2 in ('HALT', 'ODD'): ok = False; print('BAD', p, g, p2)
        elif p2 == 'END': continue
        elif q not in reach(p2, wd): ok = False; print('NOT CLOSED', p, g, q, p2, wd); break
# eps edges into control states: p -eps-> q means config (p, w) for w accepted from q; rules applied above via
# transitions from p only; make sure the closure saw them: every (pe, g, q2) with pe -eps-> q, q -g-> q2 is in rel
for (p, g, q) in rel:
    if g is None:
        for (g2, q2) in out[q]:
            if (p, g2, q2) not in rel: ok = False; print('EPS GAP', p, q, g2)
print('closure check:', 'OK' if ok else 'FAILED')

# ---- the language of W (right of the head) per head state, as a minimal DFA ----
if len(sys.argv) > 3:
    def lang(starts_):
        names = {0: '0', 1: '1', 2: 'a', 3: 'b', 'Z': '$'}
        start = frozenset(x for s in starts_ for x in ec(s))
        dfa = {}; todo = [start]; idx = {start: 0}
        while todo:
            S_ = todo.pop(); row = {}
            for g in G:
                nx = set()
                for x in S_:
                    for q in T[(x, g)]: nx |= ec(q)
                nx = frozenset(nx)
                if nx:
                    if nx not in idx: idx[nx] = len(idx); todo.append(nx)
                    row[names[g]] = idx[nx]
            dfa[idx[S_]] = row
        acc = {i for S_, i in idx.items() if FIN in S_}
        # minimize (Moore)
        part = {i: (i in acc) for i in dfa}
        while True:
            sig = {i: (part[i], tuple(sorted((g, part[j]) for g, j in dfa[i].items()))) for i in dfa}
            ids = {}; new = {i: ids.setdefault(sig[i], len(ids)) for i in dfa}
            if len(set(new.values())) == len(set(part.values())): break
            part = new
        return dfa, acc, part
    for st, form, nm in [(4, '>', 'E>'), (3, '<', '<D'), (1, '>', 'B>'), (1, '<', '<B')]:
        ss = [c for c in {p for (p, g, q) in rel if isinstance(p, tuple) and p[0] == st and p[1] == form}]
        dfa, acc, part = lang(ss)
        nst = len(set(part.values()))
        print(nm, 'minimal DFA states', nst)
        # print the minimal DFA
        rows = {}
        for i, row in dfa.items():
            rows[part[i]] = {g: part[j] for g, j in row.items()}
        s0 = part[0]
        order = [s0] + [x for x in sorted(rows) if x != s0]
        for x in order: print('  ', x, '(start)' if x == s0 else '', ' '.join(f'{g}->{y}' for g, y in sorted(rows[x].items())), 'ACC' if any(part[i] == x for i in acc) else '')
