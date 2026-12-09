"""How many calls each region gets in an overflow cascade (from the start tape until the head is back at the
engine).  usage: PREOV=file MAXT=n python3 ncalls.py FIRST LAST"""
import collections, os, sys
from sim import T, load
from parse import lparse_tokens
hist = collections.Counter(); seqs = collections.Counter(); worst = (0, None)
for li in range(int(sys.argv[1]), int(sys.argv[2])):
    tape, p, s, lo, hi = load(li); B0 = p
    if s != 'C': continue
    r, toks = lparse_tokens(tape, lo, p - 2, 0)
    if r > 4: continue
    starts = {}; e = p - 2
    for i, tk in enumerate(toks):
        starts[e] = i; e -= len(tk.split(':')[1])
    starts[e] = len(toks)  # the end
    cnt = collections.Counter(); ent = collections.defaultdict(str)
    t = 0; ov = None
    while t < int(os.environ.get('MAXT', '3000000')):
        c = tape.get(p, 0); tr = T[(s, c)]
        if tr is None: break
        if tr[0]: tape[p] = 1
        else: tape.pop(p, None)
        np_ = p + tr[1]; t += 1
        if np_ == p - 1 and np_ in starts: cnt[starts[np_]] += 1; ent[starts[np_]] += tr[2]
        if ov is None and np_ < lo: ov = t
        p = np_; s = tr[2]
        if ov is not None and p == B0: break
    for i, v in cnt.items():
        hist[v] += 1
        seqs[ent[i]] += 1
        if v > worst[0]: worst = (v, li, i, len(toks), toks[i] if i < len(toks) else 'END')
print('calls per region:', sorted(hist.items())); print('worst', worst)
print('distinct entry sequences', len(seqs)); print(seqs.most_common(12))
