#!/usr/bin/env python3
"""What can stand behind the last long block of a trio tape: a closed list of 411 forms, none of which halts (README.md).

In every width a long block that is wiped sends on either nothing or 5 visits in E, and then a very large number n of looks. How n
divides by small numbers depends on the whole past of the tape and is not known, and neither are the lengths of the blocks
behind. So here every remainder of n is tried, with and without the 5 visits, for many lengths of the blocks, starting from all 81
states of a counter of 4 digits. Each form that comes out is tried in the same way until no new one appears.

A form is the list of words and blocks, without the lengths of blocks longer than 40 digits. When such a block holds a long number the
form keeps only that fact (and the place of a half-cleared digit), and the number is drawn at random each time.

usage: tailsys.py [P] [SEED] [LOG]      remainders of n modulo P (default 1458); LOG: a log of symjoints.py, whose tapes behind the
                                       second long block are looked up in the list"""
import sys, re, random, collections
from multiprocessing import Pool
_a, sys.argv = sys.argv, ['joints.py']
from joints import Tape, Block, Halt, Stuck, H, digits
sys.argv = _a
P = int((sys.argv + [1458])[1]) if len(sys.argv) > 1 else 1458
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1

def form(t):
    out = []
    for kind, x in t.t:
        if kind == 'w': out.append(x); continue
        d = tuple(sorted(x.d.items(), key=str))
        if x.m > 40 and len(d) > 6 or any(q > 40 for q, _ in d):
            d = ('long number', next((q for q, v in d if v == H), None))
        out.append((x.m if x.m <= 40 else 'L', d))
    return tuple(out)
def tape(f, lengths, r):
    out, lengths = [], iter(lengths)
    for x in f:
        if isinstance(x, str): out.append(['w', x]); continue
        m = next(lengths) if x[0] == 'L' else x[0]
        if x[1] and x[1][0] == 'long number':
            lo = 0 if x[1][1] is None else x[1][1] + 1; d = {q: r.randrange(3) for q in range(lo, lo + r.choice([20, 31, 32]))}
            d = {q: v for q, v in d.items() if v}
            if lo: d[lo - 1] = H
        else: d = dict(x[1])
        out.append(['b', Block(m, d)])
    return Tape(out)
def successors(job):
    f, seed = job; r = random.Random(seed); out = collections.Counter(); long = sum(x[0] == 'L' for x in f if not isinstance(x, str))
    for glider in ([], [('E', 5)]):
        for rest in range(P):
            n = P * r.randrange(10 ** 15, 2 * 10 ** 15) + rest
            lengths = [int(n * r.choice([1e-6, 1e-3, .05, .3, .7, 1.1, 1.9, 3])) + r.randrange(6561) for _ in range(long - 1)]
            lengths.append(int(n * r.choice([.02, .1, .3, .6, .9, 1.2, 1.7, 2.5, 5])) + r.randrange(6561))
            t = tape(f, lengths, r)
            try: t.width(glider + [('C', n)]); out[form(t)] += 1
            except Halt: out['HALT'] += 1
            except Stuck as e: out['not modelled: ' + str(e)] += 1
    return f, out
def name(f):
    return ' '.join(x if isinstance(x, str) else f'[{x[0]}]' + ('' if x[0] != 'L' or not x[1] else '*' if x[1][0] == 'long number' else '+') for x in f)
if __name__ == '__main__':
    todo = [form(Tape([['w', '011'], ['b', Block(4, digits(x))], ['w', '011'], ['b', Block(10 ** 15, {})]])) for x in range(81)]
    seen, ends, level = set(todo), collections.Counter(), 0
    with Pool() as pool:
        while todo:
            level += 1; new = []
            for f, out in pool.imap_unordered(successors, [(f, f'{SEED} {level} {i}') for i, f in enumerate(todo)]):
                for g, n in out.items():
                    if isinstance(g, str): ends[g] += n
                    elif g not in seen: seen.add(g); new.append(g)
            print(f'step {level}: {len(todo)} forms tried, {len(new)} new, {len(seen)} in all; halts and other ends: {dict(ends)}', flush=True)
            if len(new) > 5000: sys.exit('the list does not close')
            todo = new
    for s, n in collections.Counter(map(name, seen)).most_common(): print(n, s)
    if len(sys.argv) > 3:
        def plain(s): return re.sub(r'\[[^\]:]*\]', '[L]', s)
        known = {plain(' '.join(x if isinstance(x, str) else '[L]' if x[0] == 'L' else f'[{x[0]}:' + ''.join(str(dict(x[1]).get(q, 0)) for q in range(x[0])) + ']' for x in f)) for f in seen}
        count = collections.Counter()
        for line in open(sys.argv[3]):
            m = re.search(r'(?:forms; \S+ \S+|settled:) (.*?)(?: SETTLED)?\s*$', line)
            tail = m and re.match(r'(?:011)*01 ?\S* ?\[\d+\] (?:011){6} \[[^\]]*\] (.*)', m[1])
            if tail: count[plain(tail[1]) in known] += 1
        print('tapes of the log in the list:', count[True], 'not in the list:', count[False])
