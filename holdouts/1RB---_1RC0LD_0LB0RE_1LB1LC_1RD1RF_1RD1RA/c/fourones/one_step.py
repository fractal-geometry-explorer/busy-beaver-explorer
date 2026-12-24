#!/usr/bin/env python3
"""One-step tests of families of left-end tapes (needs ./one_step, built from one_step.cpp).

  one_step.py test FAMILY N [SEED] [K]   N random members; how many halt before, or are outside the family at, the K-th next left-end tape
  one_step.py counts N [SEED]            exact exponents in the left-end tapes of N runs from random segment tapes

Families (a = 10, b = 110; P = (a^2 b^+)^*; a tape is HEAD SEG* TAIL):
  G      the family of grammar.py
  wide   G with pieces a^k b^+ for k = 2..6 after every head form, and the tails 0 a b^*, 0 a b^* 1, 1 and nothing
  tight  G with the counts seen in real runs: a pure-a head is a^0..a^2 or a^4 and more; the a's before a final 1 number 0, 2 or 3
"""
import collections, random, re, subprocess, sys
try: import re._parser as sp
except ImportError: import sre_parse as sp
W = {'a': '10', 'b': '110', '0': '0', '1': '1'}
def cut(w): return re.sub(r'(a{3})a+|(b{3})b+', lambda m: m.group(1) or m.group(2), w)
def run(words, steps=3000000, K=1, all_=0):
    inp = '\n'.join('0' + ''.join(W[c] for c in w) for w in words) + '\n'
    return subprocess.run(['./one_step', str(steps), str(K), str(all_)], input=inp, capture_output=True, text=True).stdout.split()
def sample(p, pm):
    o = ''
    for op, av in p:
        op = str(op)
        if op == 'LITERAL': o += chr(av)
        elif op in ('MAX_REPEAT', 'MIN_REPEAT'):
            lo, hi, sub = av; hi = min(hi, lo + pm) if hi > 1 else hi
            k = lo if hi > lo + 1 and random.random() < 0.35 else random.randint(lo, hi)
            for _ in range(k): o += sample(sub, pm)
        elif op == 'SUBPATTERN': o += sample(av[3], pm)
        elif op == 'BRANCH': o += sample(random.choice(av[1]), pm)
        else: raise ValueError(op)
    return o
class Family:
    def __init__(s, heads, seg, tail, extra=()):
        s.rx = [re.compile(h + '(' + seg + ')*(' + tail + ')') for h in heads] + [re.compile(e) for e in extra]
        s.p = [sp.parse(h + '(' + seg + '){0,3}(' + tail + ')') for h in heads] + [sp.parse(e) for e in extra]
    def member(s, pm=4): return sample(random.choice(s.p), pm)
    def has(s, w): return any(r.fullmatch(w) for r in s.rx)
def family(name):
    P = '(aab+)*'
    if name == 'G':
        H = ['a*', 'aab+' + P + 'a*', '0aab+a*', 'a0aab+a*', 'aabab*a*', '0abb1b+a*', 'a0abb1b+a*', 'aabbb1b+a*']
        return Family(H, '0ab*' + P + 'a*', '0ab*1|1')
    if name == 'wide':
        Q = '(a{2,6}b+)*'
        H = ['a*', 'aab+' + Q + 'a*', '0aab+' + Q + 'a*', 'a0aab+' + Q + 'a*', 'aabab*' + Q + 'a*', '0abb1b+' + Q + 'a*', 'a0abb1b+' + Q + 'a*', 'aabbb1b+' + Q + 'a*']
        return Family(H, '0ab*' + Q + 'a*', '(0ab*1?|1)?')
    if name == 'tight':
        H = ['(a{0,2}|a{4,})', 'aab+' + P + 'a*', '0aab+a*', 'a0aab+a*', 'aabab*a*', '0abb1b+a*', 'a0abb1b+a*', 'aabbb1b+a*']
        return Family(H, '0ab*' + P + 'a*', '0ab*' + P + '(a{2,3})?1', ('aab+' + P + '(a{2,3})?1',))
    raise ValueError(name)
def test(name, n, seed=1, K=1, show=12):
    g = family(name); random.seed(seed); ws = sorted({g.member() for _ in range(n)})
    res = run(ws, K=K); halt = []; to = 0; bad = collections.Counter()
    for w, o in zip(ws, res):
        if o == 'HALT': halt.append(w)
        elif o == 'TIMEOUT': to += 1
        elif not g.has(o): bad[(cut(w), cut(o))] += 1
    print('family %s: %d members, %d halt, %d outside the family at left-end tape %d, %d unfinished' % (name, len(ws), len(halt), sum(bad.values()), K, to))
    for h in sorted(halt, key=len)[:show]: print('  HALT', h)
    for k, c in sorted(bad.items(), key=lambda x: len(x[0][0]))[:show]: print('  ', k[0], '->', k[1])
def counts(n, seed=5):
    random.seed(seed); ws = []
    for _ in range(n):
        w = 'a' * random.randint(0, 12)
        for i in range(random.choice([1, 1, 2, 3])): w += '0a' + 'b' * random.randint(0, 9) + 'a' * random.randint(0, 12)
        ws.append(w + '0a' + 'b' * random.randint(0, 9) + '1')
    out = run(ws, K=100000, all_=1); ev = [o for o in out if o not in ('HALT', 'END')]
    x = collections.Counter(); z = collections.Counter()
    for e in ev:
        m = re.match(r'(a+)0a', e)
        if m: x[min(len(m.group(1)), 7)] += 1
        if not re.search(r'0ab*1$', e):
            m = re.search(r'(a*)1$', e); z[len(m.group(1))] += 1
    print(len(ev), 'left-end tapes;', out.count('HALT'), 'halts')
    print('pure-a head a^x before a segment, x: count (7 = 7 and more)', sorted(x.items()))
    print('a^z before a final 1 (tail not 0 a b^* 1), z: count', sorted(z.items()))
    for nm in ('G', 'tight'):
        g = family(nm); print('outside', nm, ':', sum(not g.has(e) for e in ev))
if __name__ == '__main__':
    a = sys.argv
    if a[1] == 'test': test(a[2], int(a[3]), int(a[4]) if len(a) > 4 else 1, int(a[5]) if len(a) > 5 else 1)
    elif a[1] == 'counts': counts(int(a[2]), int(a[3]) if len(a) > 3 else 5)
