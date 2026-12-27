# How steady the queue level is (README, "The level is regulated").
# usage: ./qsim2 NVISITS 4 > log.txt ; python3 level_law.py log.txt        (200000 visits: 7 s; 4194304: 12 min)
# Columns of the log: visit, front block n1, clean blocks, pairs, reservoir pairs, stops even/101/z3, end trips, ones.
import sys, collections
import numpy as np
D = np.loadtxt(sys.argv[1], dtype=np.int64)
v, n1, Lc, E, ones = D[:, 0], D[:, 1], D[:, 2], D[:, 8], D[:, 9]
T = (n1 + 1) // 2                                   # trips paid for by the front block
dZ = np.diff(D[:, 5]) + np.diff(D[:, 7]); dB = np.diff(D[:, 6])
print('visits', v[0], 'to', v[-1])
print('trips of a visit = (n1+1)/2:', bool(np.all(dZ + dB == T[:-1])))
print('ones gained in a visit minus (5 + Z - 2B):', collections.Counter((np.diff(ones) - (5 + dZ - 2 * dB)).tolist()).most_common(3))
print('per visit: ones %.4f, end trips %.4f' % ((ones[-1] - ones[0]) / (v[-1] - v[0]), (E[-1] - E[0]) / (v[-1] - v[0])))
# one line of descent: b(s) = the visit at which slot s first lay inside the clean prefix
F = np.maximum.accumulate(v + Lc); b = np.searchsorted(F, v, side='right')
i = len(v) - 1; ch = []
while i > 200 and b[i] < i: ch.append(i); i = b[i]
Tc = T[np.array(ch[::-1])]; d = np.diff(Tc); dz = d - d.mean(); cs = np.cumsum(dz)
print('line of descent: %d generations, T %d -> %d; change per generation mean %.3f sd %.2f min %d max %d' % (len(Tc), Tc[0], Tc[-1], d.mean(), d.std(), d.min(), d.max()))
print('  farthest the line strays from a straight line: %.1f below, %.1f above (a walk with this sd would stray about %.0f)' % (-cs.min(), cs.max(), d.std() * len(d) ** .5))
print('  autocorrelation of the changes, lags 1-4:', [round(float((dz[:-k] * dz[k:]).mean() / dz.var()), 3) for k in range(1, 5)])
k = np.polyfit(v[1000:], T[1000:].astype(float) ** 2, 1)
print('fit T^2 = %.4f v + %.1f' % (k[0], k[1]))
r = T - np.sqrt(np.maximum(np.polyval(k, v), 1)); q = (3 * ones - T.astype(float) ** 2) / (2 * T)
lo = 1024
while lo < len(v):
    s = slice(lo - v[0], min(2 * lo, v[-1]) - v[0])
    print('visits %8d-%8d  T - sqrt(fit): min %6.1f max %6.1f sd %5.2f | min T %5d | sqrt(3 ones) - T about: min %6.1f max %6.1f' % (lo, min(2 * lo, v[-1]), r[s].min(), r[s].max(), r[s].std(), T[s].min(), q[s].min(), q[s].max()))
    lo *= 2
