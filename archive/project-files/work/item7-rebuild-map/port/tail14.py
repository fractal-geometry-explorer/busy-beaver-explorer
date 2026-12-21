import sys, random; sys.path.insert(0,'/home/user/work/port')
import probe14
from cen14 import enc
def show(flags, suf, lows, vb=None):
    for low in lows:
        X = '1' + '0110' + '1011' + low[::-1]
        vbits = vb or ([1, 0, 1] + [1] + [0] * 40)
        r = probe14.step(flags, suf, X, vbits)
        E = enc(X) + suf
        if r[0] != 'V': print(low, r); continue
        L = r[3]; p = 0
        while p < min(len(L), len(E)) and L[p] == E[p]: p += 1
        p = (p // 3) * 3
        D0 = (1 << len(vbits)) - sum(1 << i for i, b in enumerate(vbits) if b)
        D1 = (1 << len(r[4])) - sum(1 << i for i, b in enumerate(r[4]) if b)
        print(f"{low:>8} {flags},{suf:<6} | {E[p:]:>24} -> {L[p:]:<26} {r[2]}  dV={len(r[4])-len(vbits)} D {D0}->{D1} steps {r[1]}")
if __name__ == '__main__':
    show(sys.argv[1], sys.argv[2], sys.argv[3:])
