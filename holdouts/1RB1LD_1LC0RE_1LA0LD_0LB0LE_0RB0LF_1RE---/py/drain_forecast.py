#!/usr/bin/env python3
"""Drain rates and emptying forecasts for the top digits of the ternary digit model.

Reads two state files written by ../../1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/lr_oacc.py
(one line: sweeps, steps, digit list) taken between the same two collapses, matches the
top digits (nonempty Z/O/T runs, far end first), and prints for each digit its run, its loss
per power of 10 of the step count, and the step count at which it runs out if that loss stays
constant. A fit, not a proof.

    python3 drain_forecast.py OLD_STATE NEW_STATE [K]
"""
import math, re, sys

def load(path):
    s = open(path).read().split()
    steps = int(s[1])
    digits = [(int(m.group(1)), m.group(2)) for t in s[2:]
              for m in [re.match(r'\[(\d+)\](\w+)$', t)] if m]
    return steps, [d for d in digits if d[1] in ('Z', 'O', 'T') and d[0] > 0], len(digits)

def main():
    s1, a, n1 = load(sys.argv[1])
    s2, b, n2 = load(sys.argv[2])
    k = int(sys.argv[3]) if len(sys.argv) > 3 else 14
    dec = math.log10(s2) - math.log10(s1)
    print('old: 10^%.2f steps, %d digits; new: 10^%.2f steps, %d digits; %.2f decades apart'
          % (math.log10(s1), n1, math.log10(s2), n2, dec))
    print('%3s %22s %14s %9s  %s' % ('i', 'run', 'loss/decade', 'ratio', 'runs out near'))
    base = None
    for i in range(k):
        r0, r1 = a[i][0], b[i][0]
        loss = (r0 - r1) / dec
        base = base or loss
        out = '10^%d steps' % (math.log10(s2) + r1 / loss) if loss > 0 else '-'
        print('%3d %22d %14.1f %9.3f  %s' % (i, r1, loss, loss / base / 3 ** i, out))

if __name__ == '__main__':
    main()
