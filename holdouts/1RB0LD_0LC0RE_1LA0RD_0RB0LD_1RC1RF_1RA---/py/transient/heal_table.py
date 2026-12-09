"""heal.py with the re-typing table (table.py) as the grammar: parse the tape behind the region as a chain of
table regions whose protocols fit (ReChain.lean's TWF), any start protocol, and check that the region's answer is
one of that protocol's calls: the state the head steps onto the region's edge in, and the state it leaves in, must be
a (call, answer) pair of the protocol (Q0: D->B, C->E, C->B; Q0d: D->B, C->D; Q1: A->B, A->D, D->B, C->D; Q2: A->C,
D->C).  Output key: (region kind, call, answer, protocol of the best parse or none, parses to within 4 cells of the
end).  SHOW=1 prints the cases with no protocol.
Re-typing test for the overflow cascade: when a region first answers out of its protocol (Q0: B or E, Q1: B or D,
Q2: C), parse what is left of the tape from that region's right edge to the left end as a WF chain (any start
protocol).  Optional EXTRA: extra region words, e.g. EXTRA="((0,'brk','0010',0),)" (the broken d0 digit of break_digits read as
a Q0 region); SHOW=1 prints where the parse stops.  Output: count, (kind, answer, protocol of the best parse,
parses to within 4 cells of the end), an example (overflow, region, cells left over, first tokens).
usage: PREOV=file MAXT=n python3 heal.py FIRST LAST"""
import collections, os, sys
from sim import T, load, s_of
import parse
from parse import lparse_tokens, wf_tokens
from table import table
TG = {}
for _k, (_o, _l, _kd, _w0, _w1) in enumerate(table()):
    TG.setdefault(_o, []).append(('t%d' % _k, (_w0, _w1) if _kd == 'digit' else (_w0,), _l))
for _q in ('Q0', 'Q0d', 'Q1', 'Q2'):
    TG.setdefault(_q, [])
PAIRS = {'Q0': {'DB', 'CE', 'CB'}, 'Q0d': {'DB', 'CD'}, 'Q1': {'AB', 'AD', 'DB', 'CD'}, 'Q2': {'AC', 'DC'}}
EXTRA = eval(os.environ.get('EXTRA', '()'))
TY = {'d0': 0, 'M': 0, 'd1': 1, 'X1': 1, 'd2': 2, 'X2': 2, 'P': 2}
OK = {0: 'BE', 1: 'BD', 2: 'C'}
res = collections.Counter(); ex = {}
for li in range(int(sys.argv[1]), int(sys.argv[2])):
    tape, p, s, lo, hi = load(li); B0 = p
    if s != 'C': continue
    r, toks = lparse_tokens(tape, lo, p - 2, 0)
    if r > 4: continue
    kind = [tk.split(':')[0] for tk in toks]
    starts = {}; e = p - 2
    for i, tk in enumerate(toks):
        starts[e] = i; e -= len(tk.split(':')[1])
    enter = {}; done = set(); t = 0; ov = None; mn = lo
    while t < int(os.environ.get('MAXT', '3000000')):
        c = tape.get(p, 0); tr = T[(s, c)]
        if tr is None: break
        if tr[0]: tape[p] = 1
        else: tape.pop(p, None)
        np_ = p + tr[1]; t += 1; mn = min(mn, np_)
        if tr[1] == -1 and np_ in starts: enter[np_] = tr[2]
        if np_ == p + 1 and p in starts:
            i = starts[p]
            if i not in done and tr[2] not in OK[TY[kind[i]]]:
                done.add(i)
                best = None
                parse.WFG = TG
                for st0 in ('Q0', 'Q0d', 'Q1', 'Q2'):
                    if (enter.get(p) or '?') + tr[2] not in PAIRS[st0]: continue
                    rr, tk2 = wf_tokens(tape, mn, p, st0)
                    if best is None or rr < best[0]: best = (rr, st0, tk2)
                if best is None: best = (99, 'none', [])
                key = (kind[i], enter.get(p), tr[2], best[1], best[0] <= 4)
                if best[1] == "none" and os.environ.get("SHOW"): print("NONE", li, i, kind[i], enter.get(p), tr[2], len(starts)-i, "behind (far..near):", s_of(tape, mn, p), "| right:", s_of(tape, p+1, p+12))
                res[key] += 1; ex.setdefault(key, (li, i, best[0], ' '.join(best[2][:6])))
        if ov is None and np_ < lo: ov = t
        p = np_; s = tr[2]
        if ov is not None and p == B0: break
for k, v in sorted(res.items(), key=lambda x: -x[1]): print(v, k, ex[k])
