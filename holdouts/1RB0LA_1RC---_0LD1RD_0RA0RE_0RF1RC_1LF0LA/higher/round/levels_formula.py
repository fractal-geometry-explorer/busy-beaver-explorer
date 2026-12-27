#!/usr/bin/env python3
"""The walker inside a full level, in closed form, against the round model (levels 0..TOP, exact integers).

Level j: N = 2^(j+4) - 3 digits, e = 2N + 3, A = (6e-38)/10, B = 9(e+17)/10, marks with gaps 2^e + A + B(-4)^m.
w = M(n) - v is what the walker's counter still lacks to its maximum, in half-cells of gap. On a mark with even gap g:
    no overflow (g/2 <= w):             w' = 4w + 5 - 2g,  n' = n + 1
    one overflow (0 < J = g/2 - w <= 4^n):  w' = 4^(n+1) + 5 - 4J,  n' = n
Odd group  (m = 1, 3, ..., C; the walker passes at n = N + 1):   w_m = (2A-5)/3 - B(-4)^m/6
Even group (m = 2, 4, ...;    the walker is at n = N):    4^(N+1) - w_m = (5-2A)/3 + B 4^m/6
Both solve the recurrence, and in both one overflow per mark is right exactly while
    (2/3) B 4^m = 0.6 (e+17) 4^m  stays below 4^(N+1) (odd) or 4^N (even)  up to a term linear in N,
so C_j is the largest odd m with 0.6(e+17)4^m < 4^(N+1). As 0.6(e+17) = 0.6(2^(j+5) + 14), the ratio of the two sides
tends to 0.6 times a power of 2: it stays away from 1 at every level, so J is a fixed fraction of 4^N there, never small."""
import sys
from fractions import Fraction as F
import model
from levels_check import D
TOP = int(sys.argv[1]) if len(sys.argv) > 1 else 40
def C(j):
    e = 2 ** (j + 5) - 3; N = 2 ** (j + 4) - 3; m = 1
    m = max(1, N + 1 - e.bit_length()); m -= 1 - m % 2
    while 6 * (e + 17) * 4 ** (m + 2) < 10 * 4 ** (N + 1): m += 2
    return m
seen = {0: 11, 1: 27, 2: 57, 3: 121, 4: 249, 5: 505, 6: 1015}
bad = [j for j in seen if C(j) != seen[j]]
print('full sizes, formula against the grown levels:', {j: C(j) for j in seen}, 'OK' if not bad else 'WRONG at %s' % bad)
worst = 0; low = {}
for j in range(0, min(TOP, 9) + 1):                  # exact recurrences and side conditions through a whole group
    e = 2 ** (j + 5) - 3; N = 2 ** (j + 4) - 3; A = F(6 * e - 38, 10); B = F(9 * (e + 17), 10); c = C(j)
    wo = lambda m: (2 * A - 5) / 3 - B * (-4) ** m / 6
    we = lambda m: 4 ** (N + 1) - (5 - 2 * A) / 3 - B * 4 ** m / 6
    mn = None
    for m in range(3, c + 1, 2):                      # m = 1 follows the odd lead gap and has its own start
        w = wo(m); g = (1 << e) + D(e, m); J = F(g, 2) - w; n = N + 1
        ok = w.denominator == 1 and w >= 0 and 2 * n + 5 <= J <= 4 ** n and 4 ** (n + 1) + 5 - 4 * J == wo(m + 2)
        if not ok: print('level', j, 'odd m', m, 'fails'); bad.append(j)
        mn = min(J, mn or J)
    for m in range(4, c, 2):                          # m = 2 likewise
        w = we(m); g = (1 << e) + D(e, m); J = F(g, 2) - w; n = N
        ok = w.denominator == 1 and w >= 0 and 2 * n + 5 <= J <= 4 ** n and 4 ** (n + 1) + 5 - 4 * J == we(m + 2)
        if not ok: print('level', j, 'even m', m, 'fails'); bad.append(j)
        low[j] = min(low.get(j, J), J)
    print('level', j, 'C', c, 'marks and side conditions: ok; smallest J, even group', int(low.get(j, 0)), ' odd group %.4f * 4^(N+1)' % float(mn / 4 ** (N + 1)), flush=True)
r = []                                                # the threshold at every level: 0.6 (e+17) 4^m / 4^(N+1) for m = C, C + 2
for j in range(0, TOP + 1):
    q = F(6 * (2 ** (j + 5) + 14), 10); a = q
    while a >= 1: a /= 16
    # up to powers of 16 (steps of two in m) and the parity of N + 1 - m
    if (2 ** (j + 4) - 2 - 1) % 2: a = a * 4 if a * 4 < 1 else a / 4
    r.append(a)
print('ratio of the last mark to the threshold, levels 0..%d: smallest %.4f, largest %.4f (limit values 0.6 * 2^-k)' % (TOP, float(min(r)), float(max(r))))
print('FORMULAS HOLD' if not bad else 'MISMATCH')
