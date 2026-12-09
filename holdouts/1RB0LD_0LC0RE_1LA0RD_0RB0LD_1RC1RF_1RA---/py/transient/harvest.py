"""Harvest the region calls of every overflow cascade (from the start tape, head in C on the engine, whose left part
parses as a chain) as single-region facts: (word, entry state, [(call state, answer)], exit state, word after).
usage: PREOV=preov.txt python3 harvest.py FIRST LAST > calls.txt   (one line per distinct fact, with a count)"""
import collections
import sys
from sim import T, load, s_of
from parse import lparse_tokens

facts = collections.Counter()
ex = {}
used = 0
for li in range(int(sys.argv[1]), int(sys.argv[2])):
    tape, p, s, lo, hi = load(li)
    B0 = p
    if s != 'C':
        continue
    r, toks = lparse_tokens(tape, lo, p - 2, 0)
    if r > 4:
        continue
    used += 1
    # region intervals [a, b] (cells), nearest first; the end cells and blank are not a region
    regs = []
    e = p - 2
    for tk in toks:
        w = tk.split(':')[1]
        regs.append((e - len(w) + 1, e))
        e -= len(w)
    start_of = {b: i for i, (a, b) in enumerate(regs)}   # right boundary cell -> region index
    left_of = {a: i for i, (a, b) in enumerate(regs)}
    stack = []   # open calls: [region index, entry state, word before, calls list, open call state]
    t = 0
    ov = None
    while t < int(__import__('os').environ.get('MAXT', '3000000')):
        c = tape.get(p, 0)
        tr = T[(s, c)]
        if tr is None:
            print('HALT', li)
            break
        if tr[0]:
            tape[p] = 1
        else:
            tape.pop(p, None)
        np_ = p + tr[1]
        ns = tr[2]
        t += 1
        if np_ == p - 1:
            if p in left_of and stack and stack[-1][0] == left_of[p]:   # leaving region leftwards: a call
                stack[-1][4] = ns
            if np_ in start_of:            # entering region from its right
                i = start_of[np_]
                a, b = regs[i]
                stack.append([i, ns, s_of(tape, a, b), [], None])
        elif np_ == p + 1:
            if p in start_of and stack and stack[-1][0] == start_of[p]:  # leaving region rightwards: exit
                i, s0, w0, calls, _ = stack.pop()
                a, b = regs[i]
                key = (w0, s0, tuple(calls), ns, s_of(tape, a, b))
                facts[key] += 1
                ex.setdefault(key, li)
            if np_ in left_of and stack and stack[-1][0] == left_of[np_] and stack[-1][4] is not None:
                stack[-1][3].append((stack[-1][4], ns))   # returning into region from its left: answer
                stack[-1][4] = None
        if ov is None and np_ < lo:
            ov = t
        p = np_
        s = ns
        if ov is not None and p == B0:
            break
print('# overflows used', used, 'distinct facts', len(facts))
for k, v in sorted(facts.items(), key=lambda x: -x[1]):
    w0, s0, calls, s1, w1 = k
    print(v, ex[k], w0, s0, ' '.join('%s>%s' % c for c in calls) or '-', s1, w1)
