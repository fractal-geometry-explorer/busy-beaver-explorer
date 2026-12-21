from ws import *
from cost import bound
import itertools, sys
def m_at(X,k):
    m=0
    for t in X[:k]:
        if t=='D': m=2*m+1
        else: b=1 if t=='i' else 0; m=(b+m)//2
    return m
def build(H, pat, effwant):
    k=len(Pre)+len(H)
    w0=Pre+H+['o' if c=='d' else 'D' for c in pat]
    X=list(w0); pure_carry(X,0,2047)
    m=m_at(X,k)
    # desired top after phase 1
    TX=[]; it=iter(effwant)
    for c in pat:
        if c=='D': TX.append('D'); m=2*m+1
        else:
            e=next(it); b=(e-m)%2; TX.append('i' if b else 'o'); m=(b+m)//2
    # carry into top during phase 1 (top all o): recompute pass through Pre+H
    Y=Pre+H; Y=list(Y); c=pure_carry(Y,0,2047)
    digs=[j for j,cc in enumerate(pat) if cc=='d']
    for bits in range(1<<len(digs)):
        T=['D' if cc=='D' else 'o' for cc in pat]
        for q,j in enumerate(digs):
            if (bits>>q)&1: T[j]='i'
        T2=list(T); pure_carry(T2,0,c)
        if T2==TX: return Pre+H+T
    return None
H=list(sys.argv[1]); pat=sys.argv[2]
nd=pat.count('d'); eff=[1]*nd if len(sys.argv)<4 else [int(x) for x in sys.argv[3]]
w=build(H,pat,eff)
e=-8; mx=-99
for t in w[40:]: e+= -1 if t=='D' else 1; mx=max(mx,e)
print('word top',''.join(w[-17:]),'final exc',e,'max',mx)
try: o,fl=epoch(w,nvis=2000000); print('ws flush',fl)
except NoFlush: print('NOFLUSH')
ct,cp,P=bound(w); print('ctype',float(ct),'cap',float(cp))
