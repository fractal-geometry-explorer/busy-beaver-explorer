#!/usr/bin/env python3
"""shrink_rule: how a large block of 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA becomes small.

The start is a tape of the main loop with an ordinary block b^w behind it (a = 10, b = 110, z = 0 or 1),
    a^(6j+4) 0 a b^j a^z  0 a b^w  a^v 0 a b^u ...   ending in 1,   with j much larger than w, w much larger than the rest, v >= 8.
It runs pass by pass until b^w changes. If the block survives with about a quarter of its size, the measured rule is
    w = 5 mod 8:   b^w a^v ...  ->  a^g 0 a b^((w+3)/4) a^(v-4) ...   g = (9w+11)/8 or (9w+27)/8; the new count is even
    otherwise:     at least one block behind b^w is swallowed as well.
usage: shrink_rule.py [RUNS [SEED]]   checks the rule on random tapes and prints how often each case came up
       shrink_rule.py meet            one pass that turns two small blocks with a large one between them into neighbours
       shrink_rule.py four            a tape with no block behind the front that builds two of them, four ordinary blocks in all
       shrink_rule.py extra SECONDS DIGITS SEED   from random tapes a^x 0 a b^y a^z 0 a b^c 1: the blocks that appear between front and tail"""
import collections, random, sys, time
from fast_run import M, Halt, direct, skip, st

def tape(x, blocks):
    """a^x and then the blocks (y, z) = 0 a b^y a^z, closed by a 1"""
    t = [('0', 1), ('10', x)]
    for y, z in blocks: t += [('0', 1), ('10', 1), ('110', y), ('10', z)]
    return [e for e in t + [('1', 1)] if e[1]]

def letters(m): return [tuple(e) for e in st(m.R)[:-1]]
def text(l): return ' '.join(c if n == 1 else f'{c}^{n}' for c, n in l)

def until_changed(m, w, passes=100):
    """the tape after the pass that changes b^w, or None"""
    for _ in range(passes):
        m.one_pass(); l = letters(m)
        if ('b', w) not in l: return l

def check(runs, seed):
    rng = random.Random(seed); big = lambda d: rng.randrange(10 ** (d - 1), 10 ** d); seen = collections.Counter()
    size = lambda: rng.choice([rng.randrange(4), rng.randrange(60), rng.randrange(60), big(10)])
    for _ in range(runs):
        j, w, z = big(30), big(20), rng.randrange(2)
        gaps = [8 + size()] + [size() for _ in range(rng.randrange(3))]; counts = [size() for _ in gaps]
        blocks = [(j, z), (w, gaps[0])] + list(zip(counts, gaps[1:] + [0]))
        l = until_changed(M(tape(6 * j + 4, blocks)), w)
        i = l and max((k for k, (c, n) in enumerate(l) if n > 10 ** 15), default=0)
        if not l or l[i][0] != 'b' or l[i][1] > w: seen['b^w is swallowed by the block before it'] += 1; continue
        new, behind = l[i][1], l[i + 1:]
        assert 0.18 < new / w < 0.26 and l[i - 2:i] == [('0', 1), ('a', 1)], text(l)
        if w % 8 == 5:
            assert new == (w + 3) // 4 and new % 2 == 0 and 8 * l[i - 3][1] - 9 * w in (11, 27), text(l)
            want = letters(M(tape(1, [(new, gaps[0] - 4)] + blocks[2:])))
            assert behind == want[want.index(('b', new)) + 1:], text(l)
            seen['w = 5 mod 8: shrinks, every block behind it stays, the new count is even'] += 1
        else:
            assert sum(n for c, n in behind if c == '0') < len(gaps), text(l)
            seen['w ' + ('even' if w % 2 == 0 else 'odd, not 5 mod 8') + ': shrinks and swallows a block'] += 1
    for k, n in sorted(seen.items()): print(f'{n:7d}  {k}')

def meet():
    m = M(tape(201166548927221785232077, [(358400321354304185711018, 0), (5, 0), (14760384, 1), (96551665, 6), (2, 0)]))
    print('start  ', text(letters(m)))
    for i in range(2): m.one_pass(); print(f'pass {i + 1} ', text(letters(m)))

def four():
    t = [('0', 2), ('10', 3), ('0', 1), ('10', 1), ('110', 16), ('10', 2), ('0', 1), ('10', 1), ('110', 5), ('1', 1)]; m = M(t)
    for i in range(1, 107):
        m.one_pass()
        if i in (1, 57, 63, 87, 95, 96, 102, 106): print(f'pass {i:3d} ', text(letters(m)))
    print('agrees with the plain simulator:', direct(t, 106).lstrip('0') == ''.join(w[::-1] * n for w, n in reversed(m.R)).strip('0'))

def standard(l):
    """the pairs (y, z) of the segments 0 a b^y a^z, without the head `0 a b^3 a^x`"""
    segs = [[]]
    for c, n in l:
        if c == '0': segs += [[] for _ in range(n)]
        else: segs[-1].append((c, n))
    segs = [s for s in segs[1:] if len(s) > 1 and s[0] == ('a', 1) and [c for c, n in s[1:]] in (['b'], ['b', 'a'])]
    out = [(s[1][1], s[2][1] if len(s) > 2 else 0) for s in segs]
    return out[1:] if out and out[0][0] == 3 else out

def extra(seconds, digits, seed):
    rng = random.Random(seed); big = lambda: rng.randrange(10 ** (digits - 1), 10 ** digits); seen = collections.Counter(); end = time.time() + seconds
    while time.time() < end:
        m = M(tape(big(), [(big(), big()), (big(), 0)])); hist = collections.deque(maxlen=20); seen['start tapes'] += 1; before = 0
        try:
            for _ in range(600):
                m.one_pass(); s = standard(letters(m)); behind = s[1:-1]; seen['left-end tapes'] += 1
                if behind:
                    seen['with %d behind the front, %s' % (len(behind), 'all even' if all(y % 2 == 0 for y, z in behind) else 'an odd one')] += 1
                    seen['times such a block appears'] += not before
                before = len(behind); skip(m.R, hist)
        except SystemExit: seen['start tapes that end in a loop for ever'] += 1
    for k, n in sorted(seen.items()): print(f'{n:8d}  {k}')

if __name__ == '__main__':
    if sys.argv[1:] == ['four']: four()
    elif sys.argv[1:2] == ['extra']: extra(float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif sys.argv[1:] == ['meet']: meet()
    else: check(int(sys.argv[1]) if len(sys.argv) > 1 else 2000, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
