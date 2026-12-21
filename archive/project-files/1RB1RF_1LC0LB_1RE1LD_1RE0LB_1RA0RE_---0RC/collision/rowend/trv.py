exec(open('exact.py').read())
U={'1001':0,'1000':1,'1011':2}
UI={0:'1001',1:'1000',2:'1011'}
def g(v): return v//3 + (4 if v%3==2 else 0)
def tail(v,L=40):
    d=[]; 
    for i in range(L): d.append(v%3); v//=3
    return ''.join(UI[x] for x in d)
def dec(X):
    s=''.join(map(str,X)); ws=[s[i:i+4] for i in range(12,len(s),4)]
    if any(w not in U for w in ws[:-1]): return None, [w for w in ws[:8]]
    return sum(U[w]*3**i for i,w in enumerate(ws[:-1])), None
import random
for v in [7,8,14,17,23,26,50,53,100,242,500,1234]:
    X=[int(c) for c in '110011001101'+tail(v)+'1000']
    seq=[v]
    for n in range(60):
        X=sendx(4,X)[1]
        w,_=dec(X)
        seq.append(w if w is not None else '*')
    # compress
    comp=[seq[0]]
    for x in seq[1:]:
        if x!=comp[-1]: comp.append(x)
    orb=[v]
    while orb[-1] not in (0,5): orb.append(g(orb[-1]))
    print(v,'trips:',comp,' g-orbit:',orb)
