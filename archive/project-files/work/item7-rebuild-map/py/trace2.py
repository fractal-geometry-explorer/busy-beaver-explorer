import sys, random
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import wsim, map as MP
from wsim import val
def mstates(h, U):
    """map states at each term: (i pairs read, mode, flag, borrow, d, effective rest E (number of remaining digits from 2i, minus borrow))"""
    s = bin(U)[:1:-1]; L = len(s)
    S = h; i = 0; k = 0; flag = False; out = []; borrow = False; d = 0; p_=0
    out.append((0, 'OQ'[S], flag, borrow, d, U))
    while True:
        if L - 2 * i < 3: return out + ['OUT']
        p = (s[2 * i] == "1") + 2 * (s[2 * i + 1] == "1"); i += 1
        if borrow:
            if p == 0: p = 3
            else: p -= 1; borrow = False
        if p == 3: k += 1; continue
        if S == 0:
            if p == 1:
                b = int(s[2*i]); d = d * 2**(5*(k+1)) + (1-b) + 2**(5*k+5)*(3*2**(2*k+3)-1)
                out.append((2*i+1,'stop', b, d)); return out
            d = d*2**(5*(k+1)) + ((3 << (2 * k + 2)) - 1) * 2**(5 * k + 5); k = 0
            if p == 0: borrow = True
            else: S = 1; flag = False
        else:
            if flag: A = (1 << (7 * k + 10)) - (1 << (5 * k + 7)); B = (1 << (7 * k + 11)) - (1 << (5 * k + 7)) - 2
            else: A = (1 << (7 * k + 9)) - (3 << (5 * k + 6)); B = (1 << (7 * k + 10)) - (3 << (5 * k + 6)) - 2
            d = d*2**(5*(k+1)) + (A if p == 0 else A + 10 if p == 2 else B); k = 0; borrow = True
            if p == 0: flag = True
            else: S = 0
        out.append((2*i, 'OQ'[S], flag, borrow, d, (U >> (2*i)) - borrow))
if __name__ != "__main__": sys.argv = [0, "0"]
random.seed(5)
for _ in range(int(sys.argv[1])):
    B = 50; n = B
    N = (1 << (B - 1)) | random.getrandbits(B - 1); h = random.getrandbits(1)
    j, b, d = MP.walk(h, N)
    if j + d.bit_length() + 3 > B: continue
    suf, h1, X, lv, vv = wsim.start(h, n, N)
    m = B - len(X)
    print('h', h, 'N low', bin(N)[:1:-1][:j+3], 'j', j)
    print('   map', [x[:5] for x in mstates(h, N)])
    rows=[]
    while True:
        rows.append((B-len(X), ''.join('1' if x else '0' for x in reversed(suf)), int(h1), (1<<lv)-vv, val(X), lv - n))
        if not suf: break
        tr=[]
        suf, h1, X, lv, vv = wsim.step1(suf, h1, X, lv, vv, tr)
        if tr: rows.append(tr[0][0][5:])
    print('   mach', rows)
