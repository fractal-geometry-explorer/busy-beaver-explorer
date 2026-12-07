#!/usr/bin/env python3
"""Probes for the two global facts (leads item 22, 7 Dec 2026) of 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC.

The round is run on the twelve-move D/E/B two-stack system (README of the machine), left stack L = region + block,
right stack W, both as Python lists with the top at the end. Start from a psim dump (c/psim.c ROUNDS 1 DUMPFILE).

  global22.py closure DUMP      factor languages of the region are not closed under the round map
  global22.py lp DUMP N T       no potential k + w.c (w <= 0 on counts c of n-grams, n <= N) is monotone over T rounds
"""
import sys, re, random

def round_(R, k):
    """One round from R (0011)^k E> blank. Returns (R', k', depth) or ('HALT',) / ('LEFT',)."""
    L = R + list('0011') * k
    h0, minh, W, st, started = len(R), len(L), [], 'E', False
    while True:
        if st == 'D':
            if not L: return ('LEFT',)
            x = L.pop(); minh = min(minh, len(L))
            if x == '1': W.append('1')
            else: L.append('1'); st = 'E'
        elif st == 'E':
            if not W:
                if started: break
                y = 'b'
            else: y = W.pop()
            started = True
            if y == 'a': L.append('0')
            elif y == '0': L.append('1')
            elif y == '1': W.append('a'); st = 'Bl'
            else: L.append('1'); st = 'Br'
        elif st == 'Bl':
            if not L: return ('LEFT',)
            z = L.pop(); minh = min(minh, len(L))
            if z == '1': W.append('a'); st = 'D'
            else: L.append('1'); st = 'Br'
        else:
            y = W.pop() if W else 'b'
            if y == '0': return ('HALT',)
            W.append({'1': '0', 'a': 'b', 'b': '0'}[y]); st = 'D'
    s, k2 = ''.join(L), 0
    while s.endswith('0011'): s, k2 = s[:-4], k2 + 1
    return (list(s), k2, h0 - minh)

def load(fn):
    m = re.match(r'([01]*)\((\d+)\)$', open(fn).read().strip())
    return list(m.group(1)), int(m.group(2))

def closure(dump):
    R, _ = load(dump); s = ''.join(R[2000:]); random.seed(1)
    for n in (6, 7, 8, 10):
        occ = {s[i:i+n] for i in range(len(s) - n + 1)}; nxt = {}
        for w in occ: nxt.setdefault(w[:-1], []).append(w[-1])
        bad = tot = 0; viol = {}
        for _ in range(300):
            w = random.choice(sorted(occ))
            while len(w) < 600 and w[-(n-1):] in nxt: w += random.choice(nxt[w[-(n-1):]])
            if len(w) < 600: continue
            RR, kk = list(w), 30
            for _ in range(40):
                out = round_(RR, kk)
                if len(out) == 1: break
                RR, kk, d = out; t = ''.join(RR)[-(d+n+2):]
                for i in range(len(t) - n + 1):
                    tot += 1
                    if t[i:i+n] not in occ: bad += 1; viol[t[i:i+n]] = viol.get(t[i:i+n], 0) + 1
                if kk < 2: break
        print(n, 'factors of the real region', len(occ), 'new factors checked', tot, 'outside the language', bad,
              sorted(viol.items(), key=lambda x: -x[1])[:4])

def lp(dump, N, T):
    import numpy as np
    from itertools import product
    from scipy.optimize import linprog
    R, _ = load(dump)
    grams = [''.join(p) for n in range(1, N + 1) for p in product('01', repeat=n)]; gi = {g: i for i, g in enumerate(grams)}
    def cnt(s):
        v = np.zeros(len(grams))
        for n in range(1, N + 1):
            for i in range(len(s) - n + 1): v[gi[s[i:i+n]]] += 1
        return v
    rows, dks = [], []
    for _ in range(T):
        R2, k2, d = round_(R, 5)          # the block only matters through its first words (blockloss.py)
        p = 0
        while p < min(len(R), len(R2)) and R[p] == R2[p]: p += 1
        q = max(0, p - N); rows.append(cnt(''.join(R2[q:])) - cnt(''.join(R[q:]))); dks.append(k2 - 5); R = R2
    A = np.array(rows); b = np.array(dks, float)
    res = linprog(np.zeros(len(grams)), A_ub=-A, b_ub=b, bounds=[(-50, 0)] * len(grams), method='highs')
    print('rounds', T, 'losing rounds', sum(x < 0 for x in dks), '->', res.message)

if __name__ == '__main__':
    if sys.argv[1] == 'closure': closure(sys.argv[2])
    else: lp(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]))
