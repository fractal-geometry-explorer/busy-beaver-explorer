"""Highway statistics of the marker map of 1RB1LE_..._---1RC: for each maximal run of identical hub-to-hub laps
of the form d^L T d^(L+1) e (the highway [1,M,n] -> [1, C-n, 2n+c]), print L, the number of repetitions, and the
entry value n0 relative to 2^L.  A PR 78-style global lap needs these to follow one affine pattern in L."""
import sys, math, re
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py')
from map import F
N = int(float(sys.argv[1]))
G = [1, 1, 1]; word = []; prevw = None; reps = 0; entry = None; last = None
res = []
for it in range(N):
    if len(G) == 3 and G[0] == 1:
        w = tuple(word)
        if w == prevw: reps += 1
        else:
            if prevw is not None and reps >= 3: res.append((prevw, reps, entry))
            prevw, reps, entry = w, 1, last
        word = []; last = list(G)
    k, m = G[0], G[1]
    if m >= k + 2:
        if word and isinstance(word[-1], int): word[-1] += 1
        else: word.append(1)
    else:
        word.append('P' if len(G)==2 and m==k+1 else ('o' if len(G)==2 and (k-m)%2 else ('e' if len(G)==2 else ('T' if m<=k else 'Q'))))
    G = F(G)
    if len(G) == 1: print('HALT at iteration', it); break
for w, r, e in res:
    s = ''.join(str(x) if isinstance(x, int) else x for x in w)
    L = w[0] if isinstance(w[0], int) else 0
    print('%-16s reps %4d  log2(n0) - L = %8.2f' % (s, r, math.log2(e[2]) - L if e else 0))
