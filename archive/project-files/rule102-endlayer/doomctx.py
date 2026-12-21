"""Which windows w make  w + '1 1_0 1$'  doomed (some parity sequence reaches a halt within D rounds)?"""
import sys, itertools, functools, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, split, END, regular
from endlayer import parse
M = FastModel(MACHINES[0]); D = int(sys.argv[1]); L = int(sys.argv[2]); SUF = parse(sys.argv[3])
@functools.lru_cache(maxsize=None)
def doom(t, k):
    U = M.G(t)
    if U == 'HALT': return 0
    if isinstance(U, str): return None
    if k == 0: return -1
    for y in (0, 1):
        n = split(U, y)
        if len(n) > 16: continue
        d = doom(n, k - 1)
        if d is not None and d >= 0: return d + 1
    return -1
body = [(1,3),(3,3),(5,3),(2,3),(4,3),(6,3),(3,0),(3,2)]
res = collections.defaultdict(list)
for n in range(L + 1):
    for w in itertools.product(body, repeat=n):
        for lead in [(), ((1,3),), ((3,3),)]:
            t = lead + tuple(w) + SUF
            d = doom(t, D)
            if d is not None and d >= 0: res[n].append((fmt(t), d))
for n in sorted(res):
    print(n, len(res[n]))
    for x in res[n][:40]: print('   ', x)
