"""Harvest the calls into the right counter's regions during each overflow transient, the out-of-step cell included.
usage: PREOV=preov.txt python3 rharvest.py FIRST LAST TRANSIENT_OUT > rcalls.txt
The right part is cut into regions at the first C-visit of the engine (position from c/transient.c) after the head is
back from the cascade: digits 010/110/100, x2 blocks 1010, and single cells where neither fits (the slip).  A call
into a region: the head steps right onto its first cell; it may call the region on its right; it leaves leftwards.
Lines: count, example overflow, cells before, entry state, calls (state>answer), exit state, cells after, and LP2 if
a long P2 happened inside the call."""
import collections
import re
import sys
from sim import T, load, s_of

lset = {}
for line in open(sys.argv[3]):
    d = dict(re.findall(r'(\w+)=([+-]?\d+)', line))
    lset[int(line.split()[0])] = (int(d['lset']), int(d['B0']) + int(d['B']))


def cut(tape, a, hi):
    regs = []
    i = a
    while i <= hi:
        w4 = s_of(tape, i, i + 3)
        if w4 == '1010':
            regs.append((i, i + 3)); i += 4
        elif w4[:3] in ('010', '110', '100'):
            regs.append((i, i + 2)); i += 3
        else:
            regs.append((i, i)); i += 1
    return regs


facts = collections.Counter()
ex = {}
for li in range(int(sys.argv[1]), int(sys.argv[2])):
    if li not in lset or lset[li][0] < 0:
        continue
    ls, B = lset[li]
    tape, p, s, lo, hi = load(li)
    t = 0; ov = None; regs = None; stack = []
    while True:
        c = tape.get(p, 0)
        tr = T[(s, c)]
        lp = s == 'C' and c == 0 and tape.get(p + 1, 0) and tape.get(p + 2, 0) and tape.get(p - 1, 0) \
            and not tape.get(p - 2, 0) and tape.get(p - 3, 0)
        if lp and stack:
            stack[-1][5] = True
        if tr[0]:
            tape[p] = 1
        else:
            tape.pop(p, None)
        np_ = p + tr[1]; ns = tr[2]; t += 1
        hi = max(hi, np_)
        if regs is not None:
            if np_ == p + 1:
                if p in rend and stack and stack[-1][0] == rend[p]:
                    stack[-1][4] = ns
                if np_ in rstart:
                    i = rstart[np_]; a, b = regs[i]
                    stack.append([i, ns, s_of(tape, a, b), [], None, False])
            elif np_ == p - 1:
                if p in rstart and stack and stack[-1][0] == rstart[p]:
                    i, s0, w0, calls, _, l2 = stack.pop()
                    a, b = regs[i]
                    key = (w0, s0, tuple(calls), ns, s_of(tape, a, b), l2)
                    facts[key] += 1; ex.setdefault(key, li)
                    if l2 and stack:
                        stack[-1][5] = True
                if np_ in rend and stack and stack[-1][0] == rend[np_] and stack[-1][4] is not None:
                    stack[-1][3].append((stack[-1][4], ns)); stack[-1][4] = None
        if ov is None and np_ < lo:
            ov = t
        p = np_; s = ns
        if ov is not None and regs is None and s == 'C' and p == B:
            regs = cut(tape, B + 3, hi)
            rstart = {a: i for i, (a, b) in enumerate(regs)}
            rend = {b: i for i, (a, b) in enumerate(regs)}
        if ov is not None and t - ov >= ls:
            break
print('# distinct', len(facts))
for k, v in sorted(facts.items(), key=lambda x: -x[1]):
    w0, s0, calls, s1, w1, l2 = k
    print(v, ex[k], w0, s0, ' '.join('%s>%s' % c for c in calls) or '-', s1, w1, 'LP2' if l2 else '')
