import sys, random
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import wsim, map as MP
def mtrace(h, U):
    s = bin(U)[:1:-1]; L = len(s)
    S = h; i = 0; k = 0; flag = False; out = []; borrow = False
    while True:
        if L - 2 * i < 3: return out + ['OUT']
        p0 = (s[2 * i] == "1") + 2 * (s[2 * i + 1] == "1"); p = p0; i += 1
        if borrow:
            if p == 0: p = 3
            else: p -= 1; borrow = False
        if p == 3: k += 1; continue
        mode = 'OQ'[S]
        if S == 0:
            if p == 1: out.append((mode, flag, 'stop', k, i)); return out
            out.append((mode, flag, ['00','01','10'][p], k, i))
            if p == 0: borrow = True
            else: S = 1; flag = False
        else:
            out.append((mode, flag, ['00','01','10'][p], k, i))
            borrow = True
            if p == 0: flag = True
            else: S = 0
random.seed(5)
for _ in range(int(sys.argv[1])):
    B = 40
    N = (1 << (B - 1)) | random.getrandbits(B - 1); h = random.getrandbits(1)
    j, b, d = MP.walk(h, N)
    if j + d.bit_length() + 3 > B: continue
    tr = []
    wsim.rebuild(h, B, N, tr)
    print('h', h, bin(N)[:1:-1][:j+3])
    print('  map:', mtrace(h, N))
    print('  mach:', [(t[0][5:], t[1], t[2], t[3]) for t in tr])
