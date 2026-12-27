#!/usr/bin/env python3
"""The layered map with any short words between the blocks: what happens after the long block fills (README.md).

layers.py stops where a visit in E meets a half-cleared digit below the top of a block. The machine goes on there: it writes
0110 over the 0000, and the cells around that place are no longer 011 and digits. Here the tape right of the first blocks is a
list of blocks of digits (0011 0001 0111, any length, sparse) and of short words of cells. A word is run cell by cell with the
machine's own table, and what it sends to the right for a long run of visits is found from the cycle of the word, so a width
costs a few thousand small steps however long the blocks are. A halt inside a word is a halt of the machine.

usage: joints.py selftest [TAPES]                      compare with the machine itself, cell by cell, on random small tapes
       joints.py MACHINE CASES SEED WIDTHS [any]       fill a short long block (see below), then WIDTHS more widths
       joints.py MACHINE survey FROM TO SEEDS WIDTHS [ERROR]   every length FROM..TO-1 (with ERROR: only those so near the real
                                                       leading digits), SEEDS starts each: how many form a short block, halt
The long block is replaced by a short one for which 3^length has nearly the leading digits (against a power of 2) of the
real one, error below 0.01 in the exponent (with `any`: any length from 60 to 200). The run starts 12 widths before the filling
with the counter of 2 digits that Width.lean leaves there, in a random state, and a last block of random size."""
import sys, os, random, collections, functools, copy
from multiprocessing import Pool
_argv, sys.argv = sys.argv, ['layers.py']
from layers import Block, H, sched3_runs, bE
sys.argv = _argv

TABLE = '1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC'
T = {}
for q, row in enumerate(TABLE.split('_')):
    for b in (0, 1):
        x = row[3 * b:3 * b + 3]
        T['ABCDEF'[q], str(b)] = None if x == '---' else (x[0], 1 if x[1] == 'R' else -1, x[2])
DIG = {0: '0011', 1: '0001', 2: '0111', H: '0000'}
class Halt(Exception): pass
class Stuck(Exception): pass
class BackInD(Exception): pass

@functools.lru_cache(maxsize=1 << 18)
def visit(word, s):
    """one visit in state s from the left: (new word, visits it makes to the right), each answered in B"""
    c, i, out, n = list(word), 0, '', 0
    while True:
        if i == len(c): out += s; s, i = 'B', i - 1; 
        if i < 0:
            if s != 'B': raise BackInD(s)
            return ''.join(c), out
        t = T[s, c[i]]
        if t is None: raise Halt('in the word ' + ''.join(c))
        c[i], d, s = t; i += d; n += 1
        if n > 100000: raise Stuck('a word does not end')

# a stream is a list of (pattern, times), pattern a string over C, E
def push(out, p, k):
    if k <= 0 or not p: return
    if len(p) > 1 and len(set(p)) == 1: k *= len(p); p = p[0]
    if out and out[-1][0] == p: out[-1] = (p, out[-1][1] + k)
    else: out.append((p, k))
def push_word(out, w):
    i = 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]: j += 1
        push(out, w[i], j - i); i = j

def cyc(step, key, k):
    """apply step() k times; it returns a stream and changes a state named by key(). Uses the cycle of the state."""
    seen, outs, out, i = {}, [], [], 0
    while i < k:
        s = key()
        if s in seen and s is not None:
            a = seen[s]; per = outs[a:]; times = (k - i) // len(per)
            if times:
                flat = [x for o in per for x in o]
                if len({p for p, _ in flat}) <= 1:
                    if flat: push(out, flat[0][0], times * sum(c for _, c in flat))
                else:
                    if sum(len(p) * c for p, c in flat) > 20000: raise Stuck('a long mixed pattern')
                    push(out, ''.join(p * c for p, c in flat), times)
                i += times * len(per)
            seen = {None: 0}
            if i >= k: break
            s = None
        if None not in seen: seen[s] = len(outs)
        o = step(); outs.append(o); i += 1
        for p, c in o: push(out, p, c)
        if len(seen) > 300000: raise Stuck('no cycle')
    return out

class Tape:
    """items: ['w', cells] or ['b', Block]; blank behind the last"""
    def __init__(s, items): s.t = items; s.norm()
    def norm(s):
        t = []
        for it in s.t:
            if it[0] == 'w' and not it[1]: continue
            if it[0] == 'b' and it[1].m == 0: continue
            if it[0] == 'w' and t and t[-1][0] == 'w': t[-1][1] += it[1]; continue
            if it[0] == 'b':
                b = it[1]
                while t and t[-1][0] == 'w' and t[-1][1].endswith('0011') and b.m > 40:
                    t[-1][1] = t[-1][1][:-4]; b.d = {q + 1: v for q, v in b.d.items()}; b.keys = [q + 1 for q in b.keys]; b.m += 1
                if t and t[-1][0] == 'w' and not t[-1][1]: t.pop()
                if t and t[-1][0] == 'b':
                    a = t[-1][1]
                    for q, v in b.d.items(): a.d[q + a.m] = v
                    a.keys = sorted(a.d); a.m += b.m; continue
            t.append(it)
        s.t = t
    def width(s, stream):
        """the visits of a width. If a word sends the head back in another state than B, the top digit of the block before it
        is made part of the word and the width is done again."""
        for _ in range(60):
            keep = copy.deepcopy(s.t)
            try: s.feed(stream); s.norm(); return
            except BackInD as e:
                # the word is found again by what stands behind it: count items from the right end of the kept tape
                state, i = e.args; s.t = keep
                w = min(i, len(keep) - 1)
                while w > 0 and not (keep[w][0] == 'w' and keep[w - 1][0] == 'b'): w -= 1
                if w == 0: raise Stuck('the first word is left in ' + state)
                b = keep[w - 1][1]; b.m -= 1; d = b.d.pop(b.m, 0)
                b.keys = sorted(b.d); keep[w][1] = DIG[d] + keep[w][1]; s.norm()
        raise Stuck('a word keeps sending the head back in ' + state)
    def feed(s, stream, i=0):
        for p, k in stream: s.one(p, k, i)
    def one(s, p, k, i):
        if i == len(s.t):                       # blank: a look writes a digit 0, a visit in E the word 011
            if set(p) == {'C'}: s.t.append(['b', Block(k * len(p), {})]); return
            if p != 'E':                        # anything else: give the word before it some blank cells
                s.t.append(['w', '0' * 12]); s.one(p, k, i); return
            s.t.append(['w', '011'])
            if k > 1: s.one('E', k - 1, i)
            return
        it = s.t[i]
        if it[0] == 'w':
            def step():
                o = []
                for c in p:
                    try: it[1], w = visit(it[1], c)
                    except BackInD as e: raise BackInD(str(e), i)
                    push_word(o, w)
                return o
            s.feed(cyc(step, lambda: it[1], k), i + 1)
            return
        b = it[1]
        if not set(p) <= {'C', 'E'}:            # other visits: run the digits as a word
            c = b.m if b.m <= 40 else 2             # of a long block, the first two digits
            s.t[i:i + 1] = [['w', ''.join(DIG[b.d.get(q, 0)] for q in range(c))],
                            ['b', Block(b.m - c, {q - c: v for q, v in b.d.items() if q >= c})]]
            s.one(p, k, i); return
        if p == 'C': s.feed([(q, c) for q, c in b.looks(k)], i + 1); return
        if H in b.d.values():                   # visits in E and a half-cleared digit: take the block apart there
            j = next(q for q in b.keys if b.d[q] == H)
            up = Block(b.m - j - 1, {q - j - 1: v for q, v in b.d.items() if q > j})
            new = [['b', Block(j, {q: v for q, v in b.d.items() if q < j})], ['w', '0000']]
            new.append(['b', up] if up.m > 40 else ['w', ''.join(DIG[up.d.get(q, 0)] for q in range(up.m))])
            s.t[i:i + 1] = new; s.one(p, k, i); return
        if p == 'E':
            r = b.add(k); s.feed([('E', r)] if r else [], i + 1); return
        def step():
            o = []
            for c in p:
                if c == 'C': o += b.looks(1)
                elif H in b.d.values(): raise Stuck('a mixed pattern meets a hole')
                else:
                    r = b.add(1)
                    if r: o.append(('E', r))
            return o
        s.feed(cyc(step, lambda: (b.m, tuple(sorted(b.d.items(), key=str))), k), i + 1)
    def show(s):
        def big(m): return str(m) if m < 10 ** 6 else '2^%d' % (m.bit_length() - 1)
        return ' '.join(it[1] if it[0] == 'w' else f'[{big(it[1].m)}{":" + "".join(str(it[1].d.get(q, 0)) for q in range(it[1].m)) if it[1].m <= 6 else ""}]' for it in s.t)
    def cells(s):
        return ''.join(it[1] if it[0] == 'w' else ''.join(DIG[it[1].d.get(q, 0)] for q in range(it[1].m)) for it in s.t)

def raw(cells, visits, limit=2000000):
    """the machine itself on the same visits: (cells, None) or (None, 'halt')"""
    c = dict(enumerate(cells)); n = 0
    for s in visits:
        i = 0
        while i >= 0:
            t = T[s, c.get(i, '0')]
            if t is None: return None, 'halt'
            c[i], d, s = t; i += d; n += 1
            if n > limit: return None, 'long'
        if s != 'B': return None, 'state ' + s
    return ''.join(c.get(i, '0') for i in range(max(c) + 1)).rstrip('0'), None

def selftest(n):
    rng = random.Random(1); count = collections.Counter()
    for _ in range(n):
        items = [['w', '011' * rng.randrange(3)]]
        for _ in range(rng.randrange(1, 4)):
            m = rng.randrange(1, 6); items.append(['b', Block(m, {q: rng.randrange(3) for q in range(m)})])
            items.append(['w', rng.choice(['011', '011', '011011', '11011011011011'[1:], '0110', '01100110001'])])
        items.pop()
        stream = [(rng.choice('CE'), rng.randrange(1, 60)) for _ in range(rng.randrange(1, 6))]
        t = Tape(items); start = t.cells()
        a, why = raw(start, ''.join(p * k for p, k in stream))
        try: t.width(stream); b, whyb = t.cells().rstrip('0'), None
        except Halt: b, whyb = None, 'halt'
        except Stuck as e: count['not modelled'] += 1; continue
        if why == 'long': continue
        assert (a, why) == (b, whyb), (start, stream, a, why, b, whyb)
        count['halt' if why else 'equal'] += 1
    print(dict(count))

LOG = 1.584962500721156
REAL = {1: (1334399889591203, 31), 2: (150770949527755462791108053396729046683945292533386151093043727222282872687, 149), 3: (40722649898, 0)}
def digits(v):
    d, i = {}, 0
    while v:
        if v % 3: d[i] = v % 3
        v //= 3; i += 1
    return d
def start(machine, M, seed):
    rng = random.Random(seed)
    W = int((M + REAL[machine][1]) * LOG) - 12; N = 2 ** W
    cnt = [['w', '011'], ['b', Block(2, digits(rng.randrange(9)))], ['w', '011'], ['b', Block(rng.randrange(50, 800) * N // 1000, {})]]
    if machine == 3: t = [['w', '011' * 6], ['b', Block(M, digits(8 * (bE(N // 2) // 81)))]]
    elif machine == 1: t = [['w', '011' * 2], ['b', Block(31, {})], ['w', '011'], ['b', Block(4, digits(rng.randrange(81)))], ['w', '011'], ['b', Block(M, {})]]
    else: t = [['b', Block(2, {})], ['w', '011' * 2], ['b', Block(149, {})], ['w', '011'], ['b', Block(2, digits(rng.randrange(9)))], ['w', '011'], ['b', Block(M, {})]]
    return W, Tape(t + cnt)
def settled(t, machine):
    """the next level has the form of Width.lean: a new long block, 011, a counter of at most 2 digits, 011, the last block"""
    big = [it for it in t.t if it[0] == 'b' and it[1].m > 40]
    return (len(big) >= {1: 3, 2: 4, 3: 3}[machine] and len(t.t) > 5 and [it[0] for it in t.t[-5:]] == list('bwbwb') and
            t.t[-2][1] == t.t[-4][1] == '011' and t.t[-3][1].m <= 2 and t.t[-5][1].m > 40)
def one(job):
    machine, M, seed, widths = job
    W, t = start(machine, M, seed)
    for k in range(W, W + 12 + widths):
        N = 2 ** k
        runs = sched3_runs(N) if machine == 3 else [('E', N), ('C', 3 * N)]
        before = t.show()
        try: t.width(runs)
        except Halt as e: return M, seed, 'HALT', k - W - 12, before
        except Stuck as e: return M, seed, 'stuck: ' + str(e), k - W - 12, before
        if settled(t, machine) and k >= W + 14: return M, seed, 'settled', k - W - 12, t.show()
    return M, seed, 'ok', widths, t.show()
def short(t):
    """a short block with the word 0110 behind it, the form that the halts come from"""
    u = t.t
    return any(a[0] == 'b' and b == ['w', '0110'] and 4 < a[1].m < 1000 for a, b in zip(u, u[1:]))
def survey(job):
    machine, M, seed, widths = job
    W, t = start(machine, M, seed); seen = ''
    for k in range(W, W + 12 + widths):
        N = 2 ** k
        try: t.width(sched3_runs(N) if machine == 3 else [('E', N), ('C', 3 * N)])
        except Halt: return M, seed, 'halt' + seen, k
        except Stuck: return M, seed, 'given up' + seen, k
        if short(t): seen = ', short block seen'
    return M, seed, 'no halt' + seen, k
def near(machine, lo=60, hi=420, err=.01):
    from mpmath import mp, log, nint
    mp.dps = 120; L = log(3) / log(2); M, x = REAL[machine]; t = (M + x) * L
    return [b for b in range(lo, hi) if abs((b + x) * L - t - nint((b + x) * L - t)) < err]
if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    if sys.argv[1] == 'selftest': selftest(int(sys.argv[2]) if len(sys.argv) > 2 else 2000); sys.exit()
    if sys.argv[2] == 'survey':
        machine, lo, hi, seeds, widths = map(int, sys.argv[1:2] + sys.argv[3:7])
        lengths = near(machine, lo, hi, float(sys.argv[7])) if len(sys.argv) > 7 else range(lo, hi)
        with Pool() as pool:
            res = pool.map(survey, [(machine, M, s, widths) for M in lengths for s in range(seeds)], chunksize=1)
        print(machine, len(lengths), 'lengths', dict(collections.Counter(r[2] for r in res)))
        print('halts (length, seed, width):', *[(r[0], r[1], r[3]) for r in res if r[2].startswith('halt')])
        print('short block at lengths', *sorted({r[0] for r in res if 'short' in r[2]})); sys.exit()
    machine, n, seed, widths = map(int, sys.argv[1:5])
    lengths = list(range(60, 200)) if 'any' in sys.argv else near(machine)
    rng = random.Random(seed)
    jobs = [(machine, rng.choice(lengths), rng.randrange(10 ** 9), widths) for _ in range(n)]
    with Pool() as pool:
        res = pool.map(one, jobs, chunksize=1)
    print(machine, dict(collections.Counter(r[2] for r in res)))
    print('widths behind the filling until settled:', sorted(r[3] for r in res if r[2] == 'settled'))
    for r in [r for r in res if r[2] not in ('ok', 'settled')][:12] + [r for r in res if r[2] == 'settled'][:4]: print(*r, sep=' | ')
