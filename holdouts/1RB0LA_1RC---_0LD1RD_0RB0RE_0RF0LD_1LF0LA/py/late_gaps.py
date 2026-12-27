#!/usr/bin/env python3
"""At which counter lengths do new distances to a halt still turn up?  (round_check.py's exact round map)

A counter of n digits that lacks c to its maximum is dangerous only when that maximum falls inside a gap: in an odd
gap with d = blanks - 2c - Z2(n) near 3 (busycoq/parametric/Halt.v: d = 3 halts), in an even gap with an overflow
J = increments left after the maximum near 2.  Both are numbers of size up to 4^n.  This script runs the round map,
lists for each length n how many different values (n, d) came up, the last round in which a new one came up, and the
smallest |d - 3| or |J - 2|.  Every round passes all side conditions of Round.v, otherwise the script stops.

usage: late_gaps.py [rounds=2000]      (2000: 15 s; 9000: about 8 min)
"""
import sys
sys.set_int_max_str_digits(0)
rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
sys.argv = ['round_check.py', '0', '0']
import round_check as rc  # noqa: E402

rc.GAPS = []
W, seen, table = rc.W, set(), {}
for k in range(1, rounds + 1):
    rc.GAPS.clear()
    W, _ = rc.predict(W)
    for n, I, c, blanks in rc.GAPS:
        d = blanks - 2 * c - rc.Z2(n)
        if I <= c or (n, d) in seen:
            continue
        seen.add((n, d))
        odd = blanks % 2
        x = abs(d - 3) if odd else abs(I - c - 2)
        t = table.setdefault((n, odd), [0, 0, x])
        t[0] += 1; t[1] = k; t[2] = min(t[2], x)
print(f'{rounds} rounds, every side condition holds')
print('digits  gap   values  last new in round  smallest distance   4^n')
for (n, odd), (m, last, x) in sorted(table.items()):
    print(f'{n:6}  {"odd " if odd else "even"}  {m:6}  {last:17}  {str(x) if x < 10**9 else "~10^%d" % (len(str(x)) - 1):17}  ~10^{len(str(4**n)) - 1}')
