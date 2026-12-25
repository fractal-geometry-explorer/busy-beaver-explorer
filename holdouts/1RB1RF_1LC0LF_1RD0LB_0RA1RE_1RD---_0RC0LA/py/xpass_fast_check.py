"""Compare xpass_fast.cpp with xpass.py (blank cells at the end of the old tape dropped, as in lean/Start.lean).

usage: python3 xpass_fast_check.py PROGRAM K      (K passes from each of the two start frames, 200 old cells compared)
"""
import subprocess, sys
import xpass as X

START = {'A': ([(6, 1), (5, 1), (2, 3), (6, 8), (1, 3)], [0, 1] * 3), 'E': ([(5, 1), (5, 1), (1, 3)], [])}

if __name__ == '__main__':
    prog, K = sys.argv[1], int(sys.argv[2])
    for q, (gs, y) in START.items():
        out = subprocess.run([prog, q, str(K), '-dump', str(K)], capture_output=True, text=True).stdout.split('\n')
        fast = [l[2:].rstrip('0') for l in out if l.startswith('D ')]
        assert len(fast) == K, (q, len(fast))
        for k in range(K):
            y = X.strip(y)
            s = ''.join('%d.%d ' % g for g in gs) + '| ' + ''.join(map(str, y[:200]))
            assert s.rstrip('0') == fast[k], (q, k, s, fast[k])
            gs, y = X.xpass(gs, y)
        print('start', q + ':', K, 'passes equal')
