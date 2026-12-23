#!/usr/bin/env python3
"""How the words above the top level change between top-end visits.

usage: engine/edges 33554432 > e.txt; python3 engine/zone_rules.py e.txt

The zone is every word above the first level run D(3J)^k with k >= 2.
1. Visits without a level return: the rewrite (old changed prefix -> new prefix, one word of context kept),
   with words <= 8 exact and longer words as variables v0, v1, ... (right side written as v_i + delta).
2. Visits with a level return: is the new zone a function of the old zone plus the first m words below it?
"""
import re, sys, collections

K = 8

def top_level(toks):
    for i, t in enumerate(toks):
        m = re.fullmatch(r'D(\d+)\^(\d+)', t)
        if m and int(m.group(1)) % 3 == 0 and int(m.group(1)) > 0:
            return int(m.group(1)) // 3, i
    return None, None

def word(t):
    m = re.fullmatch(r'D(\d+)(?:\^(\S+))?', t)
    return (int(m.group(1)), m.group(2)) if m else None

def lhs_pattern(a):
    out, vs = [], []
    for t in a:
        w = word(t)
        if w is None or w[0] <= K:
            out.append(t)
        else:
            out.append('v%d' % len(vs) + ('^' + w[1] if w[1] else ''))
            vs.append(w[0])
    return tuple(out), vs

def rhs_pattern(b, vs):
    out = []
    for t in b:
        w = word(t)
        if w is None:
            out.append(t)
            continue
        n, c = w
        cand = [(abs(n - m), i, n - m) for i, m in enumerate(vs) if abs(n - m) <= 4]
        s = 'v%d%+d' % (min(cand)[1], min(cand)[2]) if cand else ('D%d' % n if n <= K + 4 else '?')
        out.append(s + ('^' + c if c else ''))
    return tuple(out)

def rel(t, J):
    w = word(t)
    if w is None:
        return t
    n, c = w
    s = '%d' % n if n <= K else ('T%+d' % (n - 3 * J) if n >= 3 * J - 20 else 'X%d' % n)
    return s + ('^' + c if c else '')

visits = []
for line in open(sys.argv[1]):
    p = line.split()
    if p[0] != 'E':
        continue
    toks = p[4:]
    J, i = top_level(toks)
    visits.append(None if J is None else (p[3] == '1', toks, J, i))

rules = collections.defaultdict(collections.Counter)
zlen = collections.Counter()
for prev, cur in zip(visits, visits[1:]):
    if prev is None or cur is None or cur[0] or prev[2] != cur[2]:
        continue
    a, b = prev[1][:prev[3]], cur[1][:cur[3]]
    zlen[len(a)] += 1
    k = 0
    while k < min(len(a), len(b)) and a[-1 - k] == b[-1 - k]:
        k += 1
    k = max(0, k - 1)
    l, vs = lhs_pattern(a[:len(a) - k])
    rules[l][rhs_pattern(b[:len(b) - k], vs)] += 1
tot = sum(sum(c.values()) for c in rules.values())
ranked = sorted(rules.items(), key=lambda x: -sum(x[1].values()))
print('zone lengths %d..%d' % (min(zlen), max(zlen)))
print('visits without a return: %d, left sides %d' % (tot, len(rules)))
cum = 0
for j, (l, c) in enumerate(ranked):
    cum += sum(c.values())
    if j + 1 in (5, 10, 100):
        print('  top %d rules cover %.1f%%' % (j + 1, 100 * cum / tot))
for l, c in ranked[:5]:
    r, n = c.most_common(1)[0]
    print('  %6d  %s  ->  %s' % (n, ' '.join(l), ' '.join(r)))

for m in (0, 1, 2, 3, 8):
    tab = collections.defaultdict(collections.Counter)
    for prev, cur in zip(visits, visits[1:]):
        if prev is None or cur is None or not cur[0]:
            continue
        _, pt, pJ, pi = prev
        tab[tuple(rel(t, pJ) for t in pt[:pi + 1 + m])][(cur[2] - pJ,) + tuple(rel(t, pJ) for t in cur[1][:cur[3] + 1])] += 1
    rep = [c for c in tab.values() if sum(c.values()) > 1]
    print('returns, zone + %d words below: %d returns, %d keys seen twice or more, %d of them with two outcomes'
          % (m, sum(sum(c.values()) for c in tab.values()), len(rep), sum(1 for c in rep if len(c) > 1)))
