"""heal_table.py, printing the first out-of-protocol calls that do not fit the re-typing table: one DEPTH line each,
"DEPTH overflow kind call answer depth cells_to_left_end steps", where depth is how far left of the region's edge
the head went during the call and cells_to_left_end is the distance from the edge to the tape's left end when the
overflow began.  The summary lines at the end are those of heal_table.py.
usage: PREOV=file python3 sweeps.py FIRST LAST"""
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
    enter = {}; ent_t = {}; ent_min = {}; done = set(); t = 0; ov = None; mn = lo
    while t < int(os.environ.get('MAXT', '3000000')):
        c = tape.get(p, 0); tr = T[(s, c)]
        if tr is None: break
        if tr[0]: tape[p] = 1
        else: tape.pop(p, None)
        np_ = p + tr[1]; t += 1; mn = min(mn, np_)
        if tr[1] == -1 and np_ in starts: enter[np_] = tr[2]; ent_t[np_] = t; ent_min[np_] = np_
        for q in ent_min:
            if np_ < ent_min[q]: ent_min[q] = np_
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
                if best[1] == "none" or best[0] > 4: print("DEPTH", li, kind[i], enter.get(p), tr[2], p - ent_min.get(p, p), p - lo, t - ent_t.get(p, t)); 0 and print("NONE", li, i, kind[i], enter.get(p), tr[2], len(starts)-i, "behind (far..near):", s_of(tape, mn, p), "| right:", s_of(tape, p+1, p+12))
                res[key] += 1; ex.setdefault(key, (li, i, best[0], ' '.join(best[2][:6])))
        if ov is None and np_ < lo: ov = t
        p = np_; s = tr[2]
        if ov is not None and p == B0: break
for k, v in sorted(res.items(), key=lambda x: -x[1]): print(v, k, ex[k])
