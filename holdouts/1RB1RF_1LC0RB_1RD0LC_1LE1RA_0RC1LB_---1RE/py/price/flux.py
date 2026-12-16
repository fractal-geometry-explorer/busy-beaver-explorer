import sys, model, math
from model import *
from fractions import Fraction as Fr
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[1][4:]); N=int(sys.argv[1]); S=int(sys.argv[2])
DIG=('000','010')
def pureB(t,i):
    return all(x in DIG for x in t[i:-1]) and t[-1] in ('01','001','011','0111')
stat={'F':0,'E':[]}
def applyV2(k,toks):
    toks=list(toks); i=0
    while k>0:
        if i>=len(toks): raise Exception('off')
        t=toks[i]
        if t=='1110': k*=2; i+=1; continue
        if t=='01110': i+=1; continue
        if t in DIG and i<len(toks)-1:
            if pureB(toks,i): stat['F']+=k
            b=1 if t=='010' else 0; v=b+k; toks[i]=BIT[v%2]; k=v//2; i+=1; continue
        o,ops,n=law('V',toks[i:])
        toks=toks[:i]+o+model.applyops(ops,toks[i+n:]); k-=1
    return toks
def applyP2(toks):
    if toks[0] in DIG and pureB(toks,0): stat['E'].append((len(toks),''.join({'000':'0','010':'1'}.get(x,'['+x+']') for x in toks[:4])))
    o,ops,n=law('P',toks)
    return o+model.applyops(ops,toks[n:])
model.applyV=applyV2; model.applyP=applyP2
def price(Z):
    p=Fr(3)
    for x in reversed(Z[:-1]):
        if x=='1110': p=p/2
        elif x=='01110': pass
        elif x=='000': p=2*p+4
        elif x=='010': p=2*p+11
        else: return None
    return p
def Blen(Z):
    j=len(Z)-1
    while j>0 and Z[j-1] in DIG: j-=1
    return len(Z)-1-j, j
for r in range(N):
    stat['F']=0; stat['E']=[]
    b0,j0=Blen(Z); p0=price(Z)
    Z=applyP2(Z); Z=tok(''.join(Z).rstrip('0'))
    b1,j1=Blen(Z); p1=price(Z)
    if r>=S and p0 and p1:
        print(r,b0,b1,round(math.log2(float(p0)/7),3),round(math.log2(float(p1)/7),3),round(math.log2(stat['F']+1),2),len(stat['E']),' '.join(f'{L}:{w}' for L,w in stat['E']),flush=True)
