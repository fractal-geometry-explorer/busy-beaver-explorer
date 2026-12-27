"""Lead block n0 at each overflow, against 4^k (k digits): how many new digits get a regular timer.

A digit born at an overflow gets the lead block n0, which is one more than the number of sweeps since the previous
overflow (240 of the first 300 overflows), or since an internal overflow (the word 010), which resets the lead too.
After a clean cycle n0 = 4^k exactly.  When an older digit dies during the cycle, the fusion shortens the cycle, and
n0/4^k is wherever the cycle was cut.  Prints the counts and the spread of n0/4^k for the irregular ones.

usage: python3 births.py D      run (accel2.py) to 10^D steps (births.py 600: 1,766 overflows, about 2 minutes)
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.set_int_max_str_digits(0)
import accel2  # noqa: E402

lim = int(sys.argv[1])
r = accel2.Run()
E = 0
cnt = collections.Counter()
frac = []
while len(str(r.steps)) < lim:
    if r.bulk():
        continue
    if r.overflow_shape():
        k = len(r.d)
        n0 = r.chunks[0][1]
        f = n0 / 4 ** k
        if n0 == 4 ** k:
            cnt['4^k'] += 1
        elif abs(n0 - 4 ** k) <= 64:
            cnt['4^k + small'] += 1
        elif abs(n0 - 4 ** (k + 1)) <= 64:
            cnt['4^(k+1) + small'] += 1
        else:
            cnt['irregular'] += 1
            frac.append(f)
        r.overflow()
        E += 1
    else:
        r.sweep()
print('overflows', E, 'digits', len(r.d), 'steps ~10^%d' % len(str(r.steps)))
for k, v in sorted(cnt.items()):
    print('  n0 = %-12s %d' % (k, v))
qu = collections.Counter(min(int(f), 4) for f in frac)
print('irregular n0/4^k in [0,1) [1,2) [2,3) [3,4) [4,..):', [qu[i] for i in range(5)])
near = sum(1 for f in frac if min(abs(f - round(f)), 1) < 1e-3)
print('irregular ones within 0.001 of an integer:', near)
