import sys, random, collections
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import wsim, map as MP
from wsim import val
def mall(h, U):
    """map state after every pair: dict i -> (mode, flag, borrow, k, d)"""
    s = bin(U)[:1:-1]; L = len(s)
    S = h; i = 0; k = 0; flag = False; borrow = False; d = 0
    out = {0: ('OQ'[S], flag, borrow, k, d)}
    while True:
        if L - 2 * i < 3: return out
        p = (s[2 * i] == "1") + 2 * (s[2 * i + 1] == "1"); i += 1
        if borrow:
            if p == 0: p = 3
            else: p -= 1; borrow = False
        if p == 3: k += 1; out[i] = ('OQ'[S], flag, borrow, k, d); continue
        if S == 0:
            if p == 1:
                return out
            d = d*2**(5*(k+1)) + ((3 << (2 * k + 2)) - 1) * 2**(5 * k + 5); k = 0
            if p == 0: borrow = True
            else: S = 1; flag = False
        else:
            if flag: A = (1 << (7 * k + 10)) - (1 << (5 * k + 7)); B = (1 << (7 * k + 11)) - (1 << (5 * k + 7)) - 2
            else: A = (1 << (7 * k + 9)) - (3 << (5 * k + 6)); B = (1 << (7 * k + 10)) - (3 << (5 * k + 6)) - 2
            d = d*2**(5*(k+1)) + (A if p == 0 else A + 10 if p == 2 else B); k = 0; borrow = True
            if p == 0: flag = True
            else: S = 0
        out[i] = ('OQ'[S], flag, borrow, k, d)
random.seed(7)
data = collections.defaultdict(list)
OFF = int(sys.argv[1]) if len(sys.argv) > 1 else 0
for _ in range(3000):
    B = 60; n = B
    N = (1 << (B - 1)) | random.getrandbits(B - 1); h = random.getrandbits(1)
    j, b, d = MP.walk(h, N)
    if j + d.bit_length() + 3 > B: continue
    ms = mall(h, N)
    suf, h1, X, lv, vv = wsim.start(h, n, N)
    while suf:
        if suf[0]:
            m = B - len(X)
            key = (''.join('1' if x else '0' for x in reversed(suf)), int(h1))
            i = (m + OFF) // 2
            if i in ms:
                x = ms[i]
                D = (1 << lv) - vv
                raw = N >> (2 * i)
                data[key].append(dict(par=(m + OFF) % 2, st=x[:4], d=x[4], D=D, lvn=lv - n, X=val(X), raw=raw, m=m, i=i, lenX=len(X)))
        suf, h1, X, lv, vv = wsim.step1(suf, h1, X, lv, vv)
for key, rows in sorted(data.items()):
    c = collections.Counter((r['par'],) + r['st'] for r in rows)
    print(key, len(rows), dict(c))
import pickle; pickle.dump(dict(data), open('/tmp/corr.pkl', 'wb'))
