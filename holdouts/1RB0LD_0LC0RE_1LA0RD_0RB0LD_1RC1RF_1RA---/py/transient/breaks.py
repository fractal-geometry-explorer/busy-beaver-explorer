"""For each region of an overflow cascade: the calls it gets, as (entry, answer) pairs, and which of them break the
protocol of the region's kind (Q0 for d0/M, Q1 for d1/X1, Q2 for d2/X2/P; the end gets the protocol of the region
before it).  usage: PREOV=file MAXT=n python3 breaks.py FIRST LAST"""
import collections, os, sys
from sim import T, load
from parse import lparse_tokens
TY = {'d0': 0, 'M': 0, 'd1': 1, 'X1': 1, 'd2': 2, 'X2': 2, 'P': 2}
NX = {'d0': 0, 'M': 1, 'd1': 1, 'X1': 2, 'd2': 2, 'X2': 2, 'P': 0}


def protocol_breaks(q, pairs):
    """number of calls in `pairs` that do not fit protocol q, read greedily"""
    i = 0; bad = 0; badpos = []
    while i < len(pairs):
        e, a = pairs[i]
        if q == 0:
            if (e, a) == ('D', 'B') and i + 1 < len(pairs) and pairs[i + 1] == ('C', 'E'): i += 2; continue
            if (e, a) == ('D', 'B') and i + 2 < len(pairs) and pairs[i + 1] == ('C', 'B') and pairs[i + 2] == ('C', 'E'): i += 3; continue
            if (e, a) == ('D', 'B') and i + 1 == len(pairs): i += 1; continue   # trivial D-call alone
        elif q == 1:
            if (e, a) == ('A', 'B'): i += 1; continue
            if pairs[i:i + 4] == [('A', 'D'), ('D', 'B'), ('C', 'D'), ('A', 'B')]: i += 4; continue
        else:
            if (e, a) in (('A', 'C'), ('D', 'C')): i += 1; continue
        bad += 1; badpos.append(i); i += 1
    return bad, badpos


hist = collections.Counter(); kinds = collections.Counter(); late = collections.Counter(); ex = {}
for li in range(int(sys.argv[1]), int(sys.argv[2])):
    tape, p, s, lo, hi = load(li); B0 = p
    if s != 'C': continue
    r, toks = lparse_tokens(tape, lo, p - 2, 0)
    if r > 4: continue
    kind = [tk.split(':')[0] for tk in toks]
    starts = {}; ends = {}; e = p - 2
    for i, tk in enumerate(toks):
        starts[e] = i; e -= len(tk.split(':')[1])
    starts[e] = len(toks)
    kind.append('END')
    pairs = collections.defaultdict(list); openc = {}
    t = 0; ov = None
    while t < int(os.environ.get('MAXT', '3000000')):
        c = tape.get(p, 0); tr = T[(s, c)]
        if tr is None: break
        if tr[0]: tape[p] = 1
        else: tape.pop(p, None)
        np_ = p + tr[1]; t += 1
        if np_ == p - 1 and np_ in starts: openc[starts[np_]] = tr[2]
        if np_ == p + 1 and p in starts and starts[p] in openc:
            i = starts[p]; pairs[i].append((openc.pop(i), tr[2]))
        if ov is None and np_ < lo: ov = t
        p = np_; s = tr[2]
        if ov is not None and p == B0: break
    for i, pr in pairs.items():
        q = TY[kind[i]] if kind[i] != 'END' else NX[kind[i - 1]] if i > 0 else 0
        b, bp = protocol_breaks(q, pr)
        hist[b] += 1; kinds[(kind[i], b)] += 1
        if b and bp[0] > 0: late[(kind[i], bp[0])] += 1
        if b > 1: ex.setdefault((kind[i], b), (li, i, pr[:10]))
print('non-protocol calls per region:', sorted(hist.items()))
print('by kind:', sorted(kinds.items()))
print('first break not the first call (kind, index):', sorted(late.items())[:20])
for k, v in list(ex.items())[:8]: print(k, v)
