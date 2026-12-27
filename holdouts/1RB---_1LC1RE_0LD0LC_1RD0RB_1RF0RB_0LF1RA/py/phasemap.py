#!/usr/bin/env python3
"""The overflow map of 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA, the definitions of lean/Phase.lean in Python.

A configuration (M, Y, C): the head in state E between a bit string of M bits with value Y (written `b 1` per bit, lowest
bit nearest the head, after a first pair `0 1`) and a counter with value C (cells `0 0 c`, lowest digit first).
phase(M, Y, C) is the next such configuration after the string has overflowed; None when Y = 2 C + 1, where the machine
halts.

usage: phasemap.py machine MMAX    every (M, Y, C) with 3 <= M <= MMAX, C < 2^(M-1), against plain simulation (5: 0.2 s, 6: 2 s)
       phasemap.py orbit K         the first K configurations from (7, 103, 1)"""
import sys
from collections import Counter
TM = '1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA'
T = {('ABCDEF'[i], b): None if r[3 * b] == '-' else (int(r[3 * b]), r[3 * b + 1] == 'R', r[3 * b + 2])
     for i, r in enumerate(TM.split('_')) for b in (0, 1)}

def tz(H): return (H & -H).bit_length() - 1
def absorb(w, v, l):
    """l full digits become low bits of the string"""
    a = 3 * (l // 2)
    return (w + a + 1, (1 + 2 * v) << a) if l % 2 == 0 else (w + a + 3, 1 + ((1 + 2 * v) << a + 2))
def nres(w, v, l, O):
    """l full digits, then a 1, then the counter O"""
    a = 3 * (l // 2)
    if O % 2 == 0:
        x, y = absorb(w, v, l); return ('done', x + 1, y, O // 2) if l % 2 == 0 else ('J', x, y, O // 2)
    if l % 2 == 0: return 'done', w + a + 2, 2**a - 1 + (v << a + 1), O // 2
    return 'K', w + a + 2, (1 + 2 * v) << a + 1, 2 * (O // 2 + 1)
def tok(s):
    k, w, v, H = s; z = tz(H); O = H >> z + 1
    if k == 'K': return ('K' if z % 2 else 'J',) + absorb(w, v + 2 * (2**z - 1), z) + (O,)
    return nres(w, v + 6 * 2**z - 2, z + 1, O)
def phase(M, Y, C):
    if Y == 2 * C + 1: return None
    H = C + 2**(M - 1) - Y // 2
    s = nres(M, 2**(M + 1) - 2, M, 1) if Y == 2 * C else ('K', M - 1, 0, 2 * H) if Y % 2 else ('J', M, 1, H)
    while s[0] != 'done':
        if s[3] == 0: return s[1] + 1, s[2], 0
        s = tok(s)
    return s[1:]

def tape(M, Y, C):
    """left and right half, nearest cell first, without the blanks at the end"""
    l = [1, 0] + [x for i in range(M) for x in (1, Y >> i & 1)] + [1, 1]
    return l, [x for i in range(C.bit_length()) for x in (0, 0, C >> i & 1)]
def simulate(p, goal, limit=10**7):
    """plain run from the configuration p: 'reached' at the tape of goal, 'HALT' or 'limit'"""
    l, r = tape(*p); l.reverse(); r.reverse(); q = 'E'; g = None
    if goal: g = tape(*goal); g = g[0][::-1], g[1][::-1]
    for t in range(limit):
        if g and q == 'E' and len(l) == len(g[0]) and l == g[0]:
            k = 0
            while k < len(r) and r[k] == 0: k += 1
            if r[k:] == g[1]: return 'reached'
        x = T[q, r.pop() if r else 0]
        if x is None: return 'HALT'
        if x[1]: l.append(x[0])
        else: r.append(x[0]); r.append(l.pop() if l else 0)
        q = x[2]
    return 'limit'

if __name__ == '__main__':
    what, n = sys.argv[1], int(sys.argv[2])
    if what == 'machine':
        cnt = Counter()
        for M in range(3, n + 1):
            for Y in range(2**M):
                for C in range(2**(M - 1)):
                    g = phase(M, Y, C); cnt['Y = 2C + 1' if g is None else 'Y = 2C' if Y == 2 * C else 'other', simulate((M, Y, C), g)] += 1
        print(dict(cnt)); ok = all(o == ('HALT' if k == 'Y = 2C + 1' else 'reached') for k, o in cnt)
        print('ALL OK' if ok else 'BAD'); sys.exit(not ok)
    p = 7, 103, 1
    for i in range(n):
        print(i, p[0], *(x if x < 10**30 else 'about 2^%d' % (x.bit_length() - 1) for x in p[1:]))
        p = phase(*p)
        if p is None: print('HALT'); break
