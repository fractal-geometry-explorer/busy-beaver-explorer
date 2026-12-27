"""Compare xpass_fast.cpp with xpass.py (blank cells at the end of the old tape dropped, as in lean/Start.lean).

usage: python3 xpass_fast_check.py PROGRAM K [-tok]   (K passes from each of the two start frames, 200 old cells compared)
With -tok the program runs with -tok and is compared with `spass` of lean/Scan.lean (`scan`, written out below).
"""
import subprocess, sys
import xpass as X

def scan(p, q, acc, y):
    """`scan` of lean/Scan.lean."""
    while True:
        if y[:2] == [1, 0]: q += 1; y = y[2:]; continue
        if y[:4] == [0, 1, 0, 0]:
            if q == 0: p += 2
            else: acc = [(p, q)] + acc; p, q = 2, 0
            y = y[4:]; continue
        if y[:4] == [0, 0, 1, 0]:
            if q == 0: p += 2
            elif q == 1: p, q = p + 3, 0
            else: acc = [(p, q - 1)] + acc; p, q = 3, 0
            y = y[4:]; continue
        if y[:4] == [0, 1, 0, 1]:
            return (acc, [0, 1] * p + [0] + y[4:]) if q == 0 else ([(p, q)] + acc, [0] + y[4:])
        if any(y): return None
        return (acc, [0, 1] * p) if q == 0 else ([(p, q)] + acc, [])


def spass(gs, y):
    """`spass` of lean/Scan.lean."""
    pad = y + [0, 0, 0, 0]
    out = X.core(gs)
    if out is not None:
        if pad[0] != 0: return None
        r = scan(2, 0, [], pad[1:])
        return None if r is None else (r[0] + out, r[1])
    i = 0
    while i < len(gs) and X.isPass(gs[i]): i += 1
    t = X.turn(gs[i:])
    if i == 0 and t is not None and t[0] == 'E':
        P, r0 = t[1], t[2]
        if P < 1 or pad[0] != 0: return None
        r = scan(P, 2, [], pad[1:])
        return None if r is None else (r[0] + r0, r[1])
    return X.xpass(gs, y)


START = {'A': ([(6, 1), (5, 1), (2, 3), (6, 8), (1, 3)], [0, 1] * 3), 'E': ([(5, 1), (5, 1), (1, 3)], [])}

if __name__ == '__main__':
    prog, K = sys.argv[1], int(sys.argv[2]); tok = '-tok' in sys.argv[3:]; step = spass if tok else X.xpass
    for q, (gs, y) in START.items():
        out = subprocess.run([prog, q, str(K), '-dump', str(K)] + (['-tok'] if tok else []), capture_output=True, text=True).stdout.split('\n')
        fast = [l[2:].rstrip('0') for l in out if l.startswith('D ')]
        assert len(fast) == K, (q, len(fast))
        for k in range(K):
            if not tok: y = X.strip(y)
            s = ''.join('%d.%d ' % g for g in gs) + '| ' + ''.join(map(str, y[:200]))
            assert s.rstrip('0') == fast[k], (q, k, s, fast[k])
            gs, y = step(gs, y)
        print('start', q + ':', K, 'passes equal' + (' (token end moves)' if tok else ''))
