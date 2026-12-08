"""P-orbit of each phase-start word: M = number of normal P-steps before the first abnormal one, W_M, and how the
next phase-start word relates to W_M.  usage: porbit.py MACHINE PHASEFILE [maxphases]"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
sys.setrecursionlimit(100000)
from clock import Clock
m = sys.argv[1]
c = Clock(m)
starts = [l.split() for l in open(sys.argv[2]) if l.startswith('START')]
mx = int(sys.argv[3]) if len(sys.argv) > 3 else 99
def orbit(W):
    cur = bytes(W); M = 0
    k = 0
    while True:                     # find K with Q(k) normal for all k < K (doubling)
        r = c.Q(k, cur)
        if r[0] == 'abn': break
        k += 1
        if k > 4000: raise RuntimeError
    for j in range(k, -1, -1):
        r = c.Q(j, cur)
        if r[0] != 'abn':
            pre, rr, _ = r
            cur = (pre + cur[rr:]).rstrip(b'\0')
            M += 1 << j
    return M, cur
res = []
for s in starts[:mx]:
    W = bytes(int(ch) for ch in s[4]) if len(s) > 4 else b''
    M, WM = orbit(W)
    res.append((s[1], W, M, WM))
for i, (t, W, M, WM) in enumerate(res):
    b = bin(M + 1)[2:]
    print(f"start {t} |W|={len(W)} M={M} bits(M+1)={len(b)} M+1={b[:40]}{'...' if len(b)>40 else ''}")
    s = lambda x: ''.join(map(str, x))
    print("   W_M:", s(WM)[:120])
    if i + 1 < len(res):
        Wn = res[i + 1][1]
        print("   W' :", s(Wn)[:120])
        # where does W_M appear in W'?
        a = s(WM); bb = s(Wn)
        for d in range(0, len(bb) - 20):
            if bb[d:d + 60] == a[:60]:
                print("   W' = X + W_M[..] with |X| =", d, " tail equal:", bb[d:] == a, " X =", bb[:d]); break
        else:
            print("   W_M prefix not found in W'")
