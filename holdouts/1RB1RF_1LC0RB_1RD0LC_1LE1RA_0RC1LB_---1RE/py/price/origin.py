import sys, model, collections
from model import *
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[1][4:]); N=int(sys.argv[1]); S=int(sys.argv[2])
DIG=('000','010'); M={'1110':'D','01110':'o','000':'0','010':'1'}
nm=lambda t:''.join(M.get(x,'['+x+']') for x in t)
def pureB(t,i): return all(x in DIG for x in t[i:-1])
stack=['top']; cnt=collections.Counter()
olaw=model.law
def applyP2(toks):
    o,ops,n=olaw('P',toks)
    if toks[0] in DIG and pureB(toks,0) and R[0]>=S: cnt[stack[-1]]+=1
    stack.append('P('+nm(toks[:n])+')')
    r=o+model.applyops(ops,toks[n:]); stack.pop(); return r
oV=model.applyV
def applyV2(k,toks):
    toks=list(toks); i=0
    while k>0:
        t=toks[i]
        if t=='1110': k*=2; i+=1; continue
        if t=='01110': i+=1; continue
        if t in DIG and i<len(toks)-1:
            b=1 if t=='010' else 0; v=b+k; toks[i]=BIT[v%2]; k=v//2; i+=1; continue
        o,ops,n=olaw('V',toks[i:])
        stack.append('V('+nm(toks[i:i+n])+')')
        toks=toks[:i]+o+model.applyops(ops,toks[i+n:]); stack.pop(); k-=1
    return toks
model.applyV=applyV2; model.applyP=applyP2
R=[0]
for r in range(N):
    R[0]=r
    Z=applyP2(Z); Z=tok(''.join(Z).rstrip('0'))
print(cnt.most_common())
