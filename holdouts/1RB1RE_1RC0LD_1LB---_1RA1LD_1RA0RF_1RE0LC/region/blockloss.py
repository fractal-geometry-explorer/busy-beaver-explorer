"""k' >= k-1 for every region (1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC), by the abstraction of roundsafe.py with the
block kept as one stack symbol.  W starts as K 1 0 Z, now W starts as 1aab K 1 0 Z with K = (1aab)^(k-1), possibly empty (the tape right after sweep_left).
K may only be read by B> with 0 0 1 on top of L: then sweep_right (Lean: lean/Rules.lean) turns
  0 0 1 B> (1aab)^k  into  1 (0011)^(k-1) 0 0 1 0 0 1 B>,
and we push 1, M, 0,0,1,0,0,1 with M = (0011)^(k-1) as one L symbol.  Flags: K read any other way, M popped again,
M pushed out of the window (control remembers it below), or a round end (E> on Z) whose L does not end in
M (0011)^j.  No flag  =>  every round ends with k' = (k-1) + j >= k-1, whatever the region holds.
usage: python3 blockloss.py [m=10] [explicit words=2]
Result (m=10, 2 explicit words): no flag, so for every region and k >= 2 a round ends with k' >= k-1."""
import sys, re, os, collections, itertools
m = int(sys.argv[1]) if len(sys.argv) > 1 else 10
NX = int(sys.argv[2]) if len(sys.argv) > 2 else 2   # explicit block words before K
tab = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'c', 'tab.h')).read()
def arr(name):
    body = tab[tab.index(name):]; body = body[body.index('={') + 2:body.index('};')]
    nums = list(map(int, re.findall(r'-?\d+', body)))
    return [[nums[(s * 4 + x) * 4:(s * 4 + x) * 4 + 4] for x in range(4)] for s in range(6)]
RR, LL = arr('RR'), arr('LL')
FL = set(); KPOP = set(); flags = collections.Counter(); ends = collections.Counter()
def succ(ctl, g):
    """ctl = (state, form, window tuple (last = top), mbelow). Yields (ctl2, word pushed on W, top-first) or flags."""
    st, form, w, mb = ctl
    def pushL(w, s, mb):
        w2 = w + (s,)
        if len(w2) > m:
            if w2[0] == 'M': mb = True
            w2 = w2[1:]
        return w2, mb
    if form == '<':
        if w: top, rest, opts = w[-1], w[:-1], [(w[-1], w[:-1], mb)]
        else: opts = [(b, (), mb) for b in (0, 1)] + ([('M', (), mb)] if mb else [])
        for top, rest, mb2 in opts:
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
        yield ctl, ()          # K = (1aab)^j may be empty (k = 1): pop it and read on
        if st == 1 and w[-3:] == (0, 0, 1) and len(w) >= 3:
            w2, mb2 = w[:-3], mb
            for s in (1, 'M', 0, 0, 1, 0, 0, 1): w2, mb2 = pushL(w2, s, mb2)
            yield (1, '>', w2, mb2), ()
        else: FL.add(ctl); yield 'K read otherwise', None
        return
    x = 3 if g == 'Z' else g
    t = RR[st][x]
    keep = ('Z',) if g == 'Z' else ()
    if t[0] < 0: yield 'HALT', None; return
    if 'ABCDEF'[t[2]] not in 'BDE': yield 'ODD', None; return
    if t[1]:
        w2, mb2 = pushL(w, t[0], mb); yield (t[2], '>', w2, mb2), keep
    else: yield (t[2], '<', w, mb), (t[0],) + keep
FIN = 'F'
init = [(('x', e, i_), s_, ('x', e, i_ + 1) if i_ < 3 else (('x', e + 1, 0) if e + 1 < NX else 'i1')) for e in range(NX) for i_, s_ in enumerate((1, 2, 2, 3))] + [('i1', 'K', 'r1'), ('r1', 1, 'r2'), ('r2', 0, 'r3'), ('r3', 'Z', FIN)]
rel = set(init); out = collections.defaultdict(set); eps = collections.defaultdict(set)
for (p, g, q) in init: out[p].add((g, q))
# start: <D, L = arbitrary bits: empty window (all unknown), no M
start = (3, '<', (), False)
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
    for (pk, qk) in list(KPOP):
        if qk == p: work.append((pk, g, q))
    if not (isinstance(p, tuple) and len(p) == 4): continue
    for (p2, wd) in succ(p, g):
        if isinstance(p2, str):
            if p2 == 'END':
                w = p[2]
                if 'M' in w:
                    i = len(w) - 1 - w[::-1].index('M'); tail = w[i + 1:]
                    if len(tail) >= 4 * NX and len(tail) % 4 == 0 and all(tail[j:j + 4] == (0, 0, 1, 1) for j in range(0, len(tail), 4)):
                        ends['k\' = k-1+%d' % (len(tail) // 4 - NX)] += 1
                    else: flags['end without M (0011)^j: ' + ''.join(map(str, tail))] += 1
                elif p[3]: flags['end, M not in window'] += 1
                else:
                    tw = 0
                    while w[len(w) - 4 * (tw + 1):len(w) - 4 * tw] == (0, 0, 1, 1) and len(w) >= 4 * (tw + 1): tw += 1
                    ends['no sweep, k=%d: trailing 0011 in window %d' % (NX, tw)] += 1
            else: flags[p2] += 1
            continue
        if p2 == p and wd == () and g == 'K':
            for (g2, q2) in list(out[q]): work.append((p, g2, q2))
            KPOP.add((p, q)); continue
        if len(wd) == 0: work.append((p2, None, q))
        elif len(wd) == 1: work.append((p2, wd[0], q))
        else:
            mid = ('mid', p2, wd[0]); work.append((p2, wd[0], mid))
            t2 = (mid, wd[1], q)
            if t2 not in rel:
                rel.add(t2); out[mid].add((wd[1], q))
                for pe in list(eps[mid]): work.append((pe, wd[1], q))
# independent closure check
T = collections.defaultdict(set); epsout = collections.defaultdict(set)
for (p, g, q) in rel:
    if g is None: epsout[p].add(q)
    else: T[(p, g)].add(q)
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
ok = (('x', 0, 1) in reach(start, (1,)))
for (p, g, q) in list(rel):
    if g is None or not (isinstance(p, tuple) and len(p) == 4): continue
    for (p2, wd) in succ(p, g):
        if isinstance(p2, str): continue
        if p2 == p and wd == () and g == 'K':
            if any((p, g2, q2) not in rel for (g2, q2) in out[q]): ok = False
        elif q not in reach(p2, wd): ok = False
for (p, g, q) in rel:
    if g is None:
        for (g2, q2) in out[q]:
            if (p, g2, q2) not in rel: ok = False
print('closure check:', 'OK' if ok else 'FAILED')
print(f'm={m}: {len(rel)} transitions; round ends {dict(ends)}; flags {dict(flags)}')
if FL: print('K read otherwise at', sorted((('ABCDEF'[c[0]]+c[1],''.join(map(str,c[2])),c[3]) for c in FL))[:20])
