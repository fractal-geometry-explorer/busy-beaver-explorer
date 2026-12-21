import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from relax import relaxed
from scan import segs
C = collections.Counter(); M = [0, None]
def watch(t):
    cur = 0
    for x in segs(t) + ['|']:
        if x == '|':
            C[cur] += 1
            if cur > M[0]: M[0] = cur; M[1] = segs(t)
            cur = 0
        elif type(x) is str: cur += 1
for seed in range(1, 9): relaxed(seed, 6000, 0, watch=watch)
print(sorted(C.items())); print(M[0], ' '.join(map(str, M[1]))[:400])
