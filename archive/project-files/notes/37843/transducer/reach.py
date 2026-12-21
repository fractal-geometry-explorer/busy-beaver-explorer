import sys, collections
sys.argv=['x']
from tr3 import toks_of, h_scan, isrun
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import round_
from relax import relaxed
C = collections.Counter(); ex = {}
def watch(t):
    if not t or type(t[0]) is not list or t[0][0] < 2: return
    a = toks_of(t) + ['$']
    r, _ = round_(t)
    if r is None: return
    b = toks_of(r) + ['$']
    seps, ci = h_scan(a[1:]); ci += 1
    i = 1
    while i < min(len(a), len(b)) and a[i] == b[i]: i += 1
    if i >= ci: d = 0
    else: d = h_scan(a[i:ci])[0] + 1   # separators from first change to cursor (+1: change inside/after a sep start)
    k = (d, a[ci] if ci < len(a) else '$')
    C[k] += 1
    if k not in ex: ex[k] = (a[max(0,i-3):ci+3], b[max(0,i-3):ci+3])
for seed in range(1, 7): relaxed(seed, 4000, 0, watch=watch)
for k, v in sorted(C.items(), key=lambda kv: -kv[0][0])[:14]: print(k, v, [str(x)[:150] for x in ex[k]])
