#!/usr/bin/env python3
"""Candidate grammar G of left-end tapes of 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA.

A left-end tape is the tape right of the head when B reads a 0 left of every 1, written in words a = 10, b = 110
and single cells 0 and 1 (greedy from the left, b before a).  G = HEAD SEG* END with

  SEG  = 0 a b^* (a^2 b^+)^* a^*
  END  = 0 a b^* 1  |  1
  HEAD = a^*  |  a^2 b^+ (a^2 b^+)^* a^*  |  0 a^2 b^+ a^*  |  a 0 a^2 b^+ a^*  |  a^2 b a b^* a^*
       | 0 a b^2 1 b^+ a^*  |  a 0 a b^2 1 b^+ a^*  |  a^2 b^3 1 b^+ a^*

  grammar.py check FILE...        shapes printed by left_shapes or left_shapes_from: how many lie outside G
  grammar.py members SEED N PM    N random members of G (exponents 0..PM), as cells from B's cell rightwards
  grammar.py loose SEED N PM      the same with a looser segment: any runs of a's and b's after 0 a (these do halt)

Nothing here is a proof: the grammar is fitted to runs.
"""
import random, re, sys

SEG = '(0ab*(aab+)*a*)*'
END = '(0ab*1|1)'
HEADS = ['a*', 'aab+(aab+)*a*', '0aab+a*', 'a0aab+a*', 'aabab*a*', '0abb1b+a*', 'a0abb1b+a*', 'aabbb1b+a*']
RX = [re.compile(h + SEG + END) for h in HEADS]
CELLS = {'a': '10', 'b': '110', '0': '0', '1': '1'}


def in_grammar(shape):
    return any(r.fullmatch(shape) for r in RX)


def check(files):
    for f in files:
        n = halts = 0
        bad = []
        for line in open(f):
            if line.startswith('HALT'):
                halts += 1
                continue
            count, shape, example = line.split(' ', 2)
            n += 1
            if not in_grammar(shape):
                bad.append((int(count), shape, example.strip()))
        bad.sort(reverse=True)
        print(f'{f}: {n} shapes, {halts} halts, {len(bad)} shapes outside G')
        for b in bad[:20]:
            print('  ', b)


def members(seed, n, pm, loose=False):
    random.seed(seed)
    r = lambda lo=0: random.randint(lo, pm)
    seg = lambda: '0a' + 'b' * r() + ''.join('aa' + 'b' * r(1) for _ in range(random.choice([0, 0, 0, 1, 2]))) + 'a' * r()
    end = lambda: random.choice(['0a' + 'b' * r() + '1', '0a' + 'b' * r() + '1', '1'])
    if loose:
        seg = lambda: '0a' + ''.join(random.choice('ab') * r() for _ in range(random.randint(0, 5)))
    heads = [lambda: 'a' * r(),
             lambda: 'aa' + 'b' * r(1) + ''.join('aa' + 'b' * r(1) for _ in range(random.choice([0, 0, 1]))) + 'a' * r(),
             lambda: '0aa' + 'b' * r(1) + 'a' * r(), lambda: 'a0aa' + 'b' * r(1) + 'a' * r(),
             lambda: 'aaba' + 'b' * r() + 'a' * r(), lambda: '0abb1' + 'b' * r(1) + 'a' * r(),
             lambda: 'a0abb1' + 'b' * r(1) + 'a' * r(), lambda: 'aabbb1' + 'b' * r(1) + 'a' * r()]
    seen = set()
    for _ in range(n):
        w = random.choice(heads)() + ''.join(seg() for _ in range(random.randint(0, 3))) + end()
        assert loose or in_grammar(re.sub(r'(a{3})a+|(b{3})b+', lambda m: m.group(1) or m.group(2), w))
        t = '0' + ''.join(CELLS[c] for c in w)
        if t not in seen:
            seen.add(t)
            print(t)


if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[1] == 'check':
        check(sys.argv[2:])
    elif len(sys.argv) == 5 and sys.argv[1] in ('members', 'loose'):
        members(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[1] == 'loose')
    else:
        sys.exit(__doc__)
