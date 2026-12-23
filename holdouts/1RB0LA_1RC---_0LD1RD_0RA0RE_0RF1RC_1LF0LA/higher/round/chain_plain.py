#!/usr/bin/env python3
"""Plain-simulation check of the overflow-chain rule used at merges (hyb.chain), for small n and several walls:
   X 1^W(n) 0^2 [1 2^(n-1)] 01 C> 0^inf  ->  X 1^(2*4^n) 0 1^2 0 1^W(n-1) 0^2 [1 2^(n-2)] 01 C> 0^inf,
   W(2) = 20, W(n) = 4 W(n-1) + 9n + 6 (20, 113, 494, 2027, ...). X is arbitrary; the wall must be exactly W(n)
   (with another wall of the same residue the machine does something else: last lines)."""
import subprocess, sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
TM = '1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA'
def tail(n): return '0^2 1^3 0^1 ' + '1^3 0^1 1^2 0^1 ' * (n - 1) + '1^3 0^1 1^3 0^1 1^1'
def W(n): return 20 if n == 2 else 4 * W(n - 1) + 9 * n + 6
bad = 0
for X in ['', '1^3 0^1 1^2 0^1 1^5 0^1 1^40 0^1 1^2 0^1 ', '1^7 0^3 1^2 0^1 ']:
    for n in range(3, 12):
        for w2 in (W(n - 1),):
            w = W(n)
            a = X + '1^%d ' % w + tail(n); b = X + '1^%d 0^1 1^2 0^1 1^%d ' % (2 * 4**n, w2) + tail(n - 1)
            out = subprocess.run([os.path.join(HERE, 'chain_plain'), TM, a, b, str(4 * 10**9)], capture_output=True, text=True).stdout.strip()
            ok = out.startswith('REACHED'); bad += not ok
            print('X=%-3d n=%d w=%-4d w\'=%-4d %s' % (len(X), n, w, w2, out), flush=True)
for n, w2 in ((4, 20), (5, 113)):      # wrong walls: must not reach the target
    w = 4 * w2 + 9 * n + 6; a = '1^9 0^1 1^%d ' % w + tail(n); b = '1^9 0^1 1^%d 0^1 1^2 0^1 1^%d ' % (2 * 4**n, w2) + tail(n - 1)
    out = subprocess.run([os.path.join(HERE, 'chain_plain'), TM, a, b, str(10**8)], capture_output=True, text=True).stdout.strip()
    print('wrong wall n=%d w=%d: %s' % (n, w, out)); bad += out.startswith('REACHED')
print('ALL REACHED' if not bad else '%d FAILED' % bad); sys.exit(1 if bad else 0)
