#!/usr/bin/env python3
"""A class X of left-end tapes in words (a = 10, b = 110) given by local conditions, tested for safety and closure under one pass
(needs ./one_pass, built from one_pass.cpp). why(w) lists the conditions a tape breaks:
  00      two 0s in a row              stray1  a 1 that is not the last cell, except in the heads a? 0 a b^2 1 b and a^2 b^3 1 b
  0b      a b at the start or after 0  bab     b a b, except in the head a^2 b a b
  baaab   b a^k b with k >= 3          0aab    0 a^2 b, except in the heads 0 a^2 b and a 0 a^2 b
  0a4b    0 a^k b with k >= 4          0a3b    0 a^3 b with anything before it but a? 0? a* or a^2 b a*
usage: word_class.py N SEED ROUNDS   N random tapes; those in X are run for one pass, then their images in X, ROUNDS times
       word_class.py free N SEED     N random strings of runs of a, b and 0: how many create three 1s within one pass, in X and outside"""
import collections, random, re, subprocess, sys
W = {'a': '10', 'b': '110', '0': '0', '1': '1'}
def why(w):
    r = []
    if '00' in w: r.append('00')
    if re.search('1.', re.sub(r'^(a?0abb1b|aabbb1b)', 'H', w)): r.append('stray1')
    if re.search('0b|^b', w): r.append('0b')
    if re.search('bab', re.sub('^aabab', 'Hb', w)): r.append('bab')
    if re.search('baaa+b', w): r.append('baaab')
    if re.search('0aab', re.sub(r'^a?0aab', 'H', w)): r.append('0aab')
    if re.search('0aaaa+b', w): r.append('0a4b')
    for m in re.finditer('0aaab', w):
        if not re.fullmatch('a?0?a*|aaba*', w[:m.start()]): r.append('0a3b'); break
    return r
def tapes(n):
    seen = set(); R = lambda: random.choice([1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8, 9, 12])
    while len(seen) < n:
        w = random.choice(['', '', '', '0aab', 'a0aab', 'aabab', 'aab', 'aabb', '0abb1b', 'a0abb1b', 'aabbb1b'])
        for _ in range(random.randint(0, 6)):
            k = random.random()
            if k < .3: w += 'a' * R()
            elif k < .4: w += '0'
            elif k < .65: w += '0a' + 'b' * random.choice([0, 1, 1, 2, 3, 4, 5, 8])
            elif k < .8: w += '0aaa' + 'b' * random.choice([1, 2, 3, 5])
            elif k < .9: w += 'b' * R()
            else: w += 'aa' + 'b' * R()
        seen.add(w + random.choice(['', '1', '1', '0a' + 'b' * random.randint(0, 6) + '1']))
    return sorted(seen)
def one_pass(ws, steps=3000000):
    inp = '\n'.join('0' + ''.join(W[c] for c in w) for w in ws) + '\n'
    out = subprocess.run(['./one_pass', str(steps), '1'], input=inp, capture_output=True, text=True).stdout.rstrip('\n').split('\n')
    return [l.split('\t')[1] for l in out]
def free(n):
    seen = set()
    while len(seen) < n:
        w = ''; prev = ''
        for _ in range(random.randint(1, 7)):
            t = random.choice([c for c in 'ab0' if c != prev]); prev = t
            w += t * (1 if t == '0' else random.choice([1, 1, 2, 2, 3, 4, 5, 6, 7, 9]))
        seen.add(w + random.choice(['', '1']))
    return sorted(seen)
if __name__ == '__main__' and sys.argv[1] == 'free':
    random.seed(int(sys.argv[3])); ws = free(int(sys.argv[2])); c = collections.Counter()
    for w, r in zip(ws, one_pass(ws)): c[('in X' if not why(w) else 'outside X', r.split()[0])] += 1
    print(len(ws), 'tapes:', dict(c)); sys.exit()
if __name__ == '__main__':
    n, seed, rounds = map(int, sys.argv[1:4]); random.seed(seed)
    ws = [w for w in tapes(n) if not why(w)]
    for it in range(rounds):
        c = collections.Counter(); ex = {}; nxt = set()
        for w, r in zip(ws, one_pass(ws)):
            k = r.split()
            if k[0] != 'NEXT': key = k[0]
            else:
                o = k[1] if len(k) > 1 else ''; key = ','.join(why(o)) or 'in X'
                if key == 'in X': nxt.add(o)
            c[key] += 1; ex.setdefault(key, (w, r[:70]))
        print('round %d: %d tapes in X: %s' % (it + 1, len(ws), dict(c)))
        for k, (w, r) in ex.items():
            if k != 'in X': print('   %-8s %s -> %s' % (k, w[:50], r))
        ws = sorted(nxt)
