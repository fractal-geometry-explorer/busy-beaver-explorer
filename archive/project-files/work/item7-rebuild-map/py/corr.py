import sys, random, collections
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import wsim, map as MP
from wsim import val
from trace2 import mstates
random.seed(7)
data = collections.defaultdict(list)
for _ in range(4000):
    B = 60; n = B
    N = (1 << (B - 1)) | random.getrandbits(B - 1); h = random.getrandbits(1)
    j, b, d = MP.walk(h, N)
    if j + d.bit_length() + 3 > B: continue
    ms = [x for x in mstates(h, N) if x != 'OUT']
    terms = {x[0]: x for x in ms if x[1] != 'stop'}
    suf, h1, X, lv, vv = wsim.start(h, n, N)
    while True:
        m = B - len(X)
        key = (''.join('1' if x else '0' for x in reversed(suf)), int(h1))
        # candidate map boundaries: all term boundaries with 2i <= m+1
        cands = [(i, x) for i, x in terms.items() if i <= m + 2]
        i, x = max(cands)
        data[key].append((m - i, x[1], x[2], x[3], x[4], (1 << lv) - vv, lv - n, val(X), N >> m, (N >> i), i, m))
        if not suf: break
        suf, h1, X, lv, vv = wsim.step1(suf, h1, X, lv, vv)
for key, rows in sorted(data.items()):
    c = collections.Counter((r[0], r[1], r[2], r[3]) for r in rows)
    print(key, len(rows), dict(c))
