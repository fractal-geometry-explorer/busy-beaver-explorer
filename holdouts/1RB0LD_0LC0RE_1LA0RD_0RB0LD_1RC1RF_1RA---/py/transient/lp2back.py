"""For every long P2 after an overflow: how the head next comes back onto the window cell a from the left (state,
steps after the P2), and the cells a-3..a+2 at the P2.  usage: PREOV=preov.txt python3 lp2back.py FIRST LAST"""
import collections
import sys
from sim import T, load, s_of
cnt = collections.Counter()
for li in range(int(sys.argv[1]), int(sys.argv[2])):
    tape, p, s, lo, hi = load(li)
    t = 0; ov = None; open_ = []
    while t < 400000:
        c = tape.get(p, 0); tr = T[(s, c)]
        if tr is None:
            print('HALT', li); break
        if ov is not None and s == 'C' and c == 0 and tape.get(p + 1, 0) and tape.get(p + 2, 0) and tape.get(p - 1, 0) \
                and not tape.get(p - 2, 0) and tape.get(p - 3, 0):
            open_.append([p, t, s_of(tape, p - 4, p + 3)])
        if tr[0]: tape[p] = 1
        else: tape.pop(p, None)
        np_ = p + tr[1]; ns = tr[2]; t += 1
        for o in list(open_):
            if np_ == o[0] and p == o[0] - 1:
                print(li, 'P2 at', o[1] - ov, 'ctx', o[2], 'back in', ns, 'after', t - o[1]); cnt[ns] += 1; open_.remove(o)
        if ov is None and np_ < lo: ov = t
        p = np_; s = ns
        if ov is not None and not open_ and t - ov > 300000: break
    for o in open_: print(li, 'P2 never back', o)
print(cnt)
