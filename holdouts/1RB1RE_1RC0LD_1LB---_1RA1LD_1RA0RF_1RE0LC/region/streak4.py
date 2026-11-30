"""At most 3 lost block words in a row, for every region (1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC).

blockloss.py follows one round with the left side abstracted to its top m pairs (the window) over arbitrary bits.
Here the window at the start of a round may already be partly known: a tuple u of bits (top last) on top of
arbitrary bits.  For each such u we saturate one round exactly as blockloss.py does (W exact, block K = (1aab)^j with
j >= 1, so k >= NX + 1), and read off every reachable round end  L = X 1 M (0011)^NX  (flags otherwise).  The block
after the round is all trailing 0011 words of L (as batch.c and psim.c count it), so

    k' = k - 1 + t,   t = number of trailing 0011 words of X 1,

and the next region is X 1 without those t words.  Its known top is what the window holds below M, minus the 4t
stripped pairs; when the 0011 words reach the bottom of the known part, t is not known and every t >= that count is
taken (the next window is then empty).  The region at a round start never ends in 0011 (else that word would be
counted in the block), so a start window ending in 0011 is dropped.

This gives a finite graph on known windows, from the empty window (an arbitrary region).  Every edge is labelled with
dk = t - 1.  If no path has 4 edges with dk = -1 in a row, then for every region and every k >= NX + 4 the block
never loses 4 words in 4 consecutive rounds (k stays >= NX + 1 through them, as the saturation assumes).
usage: python3 streak4.py [m=10] [NX=2]      (SHOW=1 prints the graph)
Result: does not close.  For m = 10 to 16 (16: 84 windows, 2.6e7 transitions, 2 minutes) the loss edges contain a
cycle, e.g. 0111101001 -> 0111101001, which concrete runs show to be spurious (README).
"""
import sys, re, os, collections
m = int(sys.argv[1]) if len(sys.argv) > 1 else 10
NX = int(sys.argv[2]) if len(sys.argv) > 2 else 2
tab = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'c', 'tab.h')).read()
def arr(name):
    body = tab[tab.index(name):]; body = body[body.index('={') + 2:body.index('};')]
    nums = list(map(int, re.findall(r'-?\d+', body)))
    return [[nums[(s * 4 + x) * 4:(s * 4 + x) * 4 + 4] for x in range(4)] for s in range(6)]
RR, LL = arr('RR'), arr('LL')

def pushL(w, s, mb):
    """Push s on the window.  Below M (pushed by sweep_right) nothing is ever read again (else the flag 'M popped'),
    so the pairs below M are kept in full and only the part above M is bounded by m."""
    w2 = w + (s,)
    if 'M' in w2:
        if len(w2) - 1 - w2.index('M') > m: mb = True; w2 = w2[:-1] + ('?',)   # flagged below
    elif len(w2) > m: w2 = w2[1:]
    return w2, mb

def succ(ctl, g):
    """As in blockloss.py, but K is never empty."""
    st, form, w, mb = ctl
    if form == '<':
        if w: opts = [(w[-1], w[:-1], mb)]
        else: opts = [(b, (), mb) for b in (0, 1)]
        for top, rest, mb2 in opts:
            if top == '?': yield 'overflow above M', None; continue
            if top == 'M': yield 'M popped', None; continue
            t = LL[st][top]
            if t[0] < 0: yield 'HALT', None; continue
            if 'ABCDEF'[t[2]] not in 'BDE': yield 'ODD', None; continue
            if t[1]:
                w2, mb3 = pushL(rest, t[0], mb2); yield (t[2], '>', w2, mb3), (g,)
            else: yield (t[2], '<', rest, mb2), (t[0], g)
        return
    if g == 'Z' and st == 4:
        yield 'END', None; return
    if g == 'K':
        if st == 1 and len(w) >= 3 and w[-3:] == (0, 0, 1):
            w2, mb2 = w[:-3], mb
            for s in (1, 'M', 0, 0, 1, 0, 0, 1): w2, mb2 = pushL(w2, s, mb2)
            yield (1, '>', w2, mb2), ()
        else: yield 'K read otherwise', None
        return
    x = 3 if g == 'Z' else g
    t = RR[st][x]
    keep = ('Z',) if g == 'Z' else ()
    if t[0] < 0: yield 'HALT', None; return
    if 'ABCDEF'[t[2]] not in 'BDE': yield 'ODD', None; return
    if t[1]:
        w2, mb2 = pushL(w, t[0], mb); yield (t[2], '>', w2, mb2), keep
    else: yield (t[2], '<', w, mb), (t[0],) + keep

WORD = (0, 0, 1, 1)
def round_from(u):
    """Saturate one round from <D with known window u.  Returns (set of end windows below M, flags, #transitions)."""
    FIN = 'F'
    init = [(('x', e, i_), s_, ('x', e, i_ + 1) if i_ < 3 else (('x', e + 1, 0) if e + 1 < NX else 'i1'))
            for e in range(NX) for i_, s_ in enumerate((1, 2, 2, 3))] + [('i1', 'K', 'r1'), ('r1', 1, 'r2'), ('r2', 0, 'r3'), ('r3', 'Z', FIN)]
    rel = set(init); out = collections.defaultdict(set); eps = collections.defaultdict(set)
    for (p, g, q) in init: out[p].add((g, q))
    ends = set(); flags = collections.Counter()
    start = (3, '<', tuple(u), False)
    work = [(start, 1, ('x', 0, 1))]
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
        if not (isinstance(p, tuple) and len(p) == 4): continue
        for (p2, wd) in succ(p, g):
            if isinstance(p2, str):
                if p2 == 'END':
                    w = p[2]
                    if p[3]: flags['overflow above M'] += 1
                    elif 'M' in w:
                        i = len(w) - 1 - w[::-1].index('M'); tail = w[i + 1:]
                        if tail == WORD * NX: ends.add(w[:i])
                        else: flags['end without M (0011)^NX: ' + ''.join(map(str, tail))] += 1
                    else: flags['end without sweep'] += 1
                else: flags[p2] += 1
                continue
            if len(wd) == 0: work.append((p2, None, q))
            elif len(wd) == 1: work.append((p2, wd[0], q))
            else:
                mid = ('mid', p2, wd[0]); work.append((p2, wd[0], mid))
                t2 = (mid, wd[1], q)
                if t2 not in rel:
                    rel.add(t2); out[mid].add((wd[1], q))
                    for pe in list(eps[mid]): work.append((pe, wd[1], q))
    return ends, flags, len(rel)

def strip(x):
    """x = known top of X 1 (over arbitrary bits).  Yields (t, next window) for every possible t."""
    t = 0
    while len(x) >= 4 * (t + 1) and x[len(x) - 4 * (t + 1):len(x) - 4 * t] == WORD: t += 1
    rest = x[:len(x) - 4 * t]
    yield t, rest                       # exactly t words, the next pair below is not ...0011
    # rest may still end in 0011 below the known part only if rest is a suffix of 0011 words (incl. empty)
    k = len(rest)
    if k < 4 and rest == WORD[4 - k:]:
        yield t + 1, ()                 # at least one more word, unknown how many: covers t + 1, t + 2, ...

nodes = {(): None}; todo = [()]; edges = collections.defaultdict(set); allflags = collections.Counter(); ntr = 0
while todo:
    u = todo.pop()
    if len(u) >= 4 and u[-4:] == WORD: nodes[u] = 'dropped'; continue
    ends, fl, n = round_from(u); ntr += n
    allflags.update(fl)
    for x in ends:
        for t, v in strip(x):
            edges[u].add((t - 1 if t <= 2 else '>=+%d' % (t - 1), v))
            if v not in nodes: nodes[v] = None; todo.append(v)
print(f'm={m} NX={NX}: {len(nodes)} windows, {sum(len(e) for e in edges.values())} edges, {ntr} transitions in all')
print('flags:', dict(allflags) or 'none')
dks = collections.Counter(d for e in edges.values() for d, _ in e); print('block changes on edges:', dict(dks))
# longest run of losses: longest path in the subgraph of dk = -1 edges (cycle => unbounded)
loss = {u: [v for d, v in edges[u] if d == -1] for u in edges}
memo = {}; onstack = set(); cyc = [False]
def longest(u):
    if u in memo: return memo[u]
    if u in onstack: cyc[0] = True; return 10 ** 9
    onstack.add(u)
    best = 0
    for v in loss.get(u, []):
        best = max(best, 1 + longest(v))
    onstack.discard(u); memo[u] = best; return best
sys.setrecursionlimit(100000)
L = max(longest(u) for u in nodes)
print('longest run of losses:', 'unbounded (cycle)' if cyc[0] else L)
if not cyc[0]:
    u = max(nodes, key=lambda u: memo.get(u, 0)); path = [u]
    while loss.get(u):
        u = max(loss[u], key=lambda v: memo.get(v, 0)); path.append(u)
    print('a longest path of windows:', ' -> '.join(''.join(map(str, p)) or '.' for p in path))
if os.environ.get('SHOW'):
    for u in sorted(edges, key=len): print(''.join(map(str, u)) or '.', '->', sorted((str(d), ''.join(map(str, v)) or '.') for d, v in edges[u]))
