import sys, itertools, functools, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, split, END
M = FastModel(MACHINES[0])
DEPTH = int(sys.argv[1]); L = int(sys.argv[2])
@functools.lru_cache(maxsize=None)
def doom(t, k):
    U = M.G(t)
    if U == 'HALT': return 0
    if isinstance(U, str): return None   # out of model
    if k == 0: return -1
    best = -1
    for y in (0, 1):
        n = split(U, y)
        if len(n) > 14: continue
        d = doom(n, k - 1)
        if d is not None and d >= 0:
            return d + 1
    return -1
body = [(m, s) for m in range(1, 8) for s in (3, 0, 2)]
ends = [(m, END) for m in range(1, 5)]
res = collections.Counter(); ex = collections.defaultdict(list)
for n in range(L):
    for bd in itertools.product(body, repeat=n):
        for e in ends:
            t = tuple(bd) + (e,)
            d = doom(t, DEPTH)
            res[d] += 1
            if d is not None and d >= 0 and len(ex[d]) < 15: ex[d].append(fmt(t))
print(res)
for d in sorted(ex): print(d, ex[d])
