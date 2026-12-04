import sys, math, collections, json
from fractions import Fraction
K=12
MAXPOS=3000
def parse(f):
    D={}
    for line in open(f):
        a=line.split(' | ')[0].split(); m=a[0]; ev=[]
        for e in a[1:]:
            s,lo,hi,st=e.split(':'); ev.append((int(s),int(lo),int(hi),st))
        D[m]=ev
    return D
def seqs(ev):
    # R: extent hi at each turn from right (event side 0 marks end of right run); L: lo at each side-1 event
    R=[hi for s,lo,hi,st in ev if s==0]; L=[lo for s,lo,hi,st in ev if s==1]
    return {'R':R,'L':L}
def canon(w):
    g=0
    for x in w: g=math.gcd(g,x)
    if g==0: return None
    w=[x//g for x in w]
    for x in w:
        if x!=0:
            if x<0: w=[-y for y in w]
            break
    return tuple(w)
def trivial(w):
    if len(set(w))<3: return True
    # geometric?
    if all(w[i]!=0 for i in range(len(w))):
        r=[Fraction(w[i+1],w[i]) for i in range(len(w)-1)]
        if len(set(r))==1: return True
    return False
if __name__=='__main__':
    D=parse(sys.argv[1])
    idx=collections.defaultdict(set)
    for m,ev in D.items():
        S=seqs(ev)
        for side,x in S.items():
            d2=[x[i+2]-2*x[i+1]+x[i] for i in range(len(x)-2)]
            for t in range(0,min(len(d2)-K+1,MAXPOS)):
                w=d2[t:t+K]
                if trivial(w): continue
                c=canon(w)
                if c: idx[c].add((m,side,t))
    pairs=collections.defaultdict(set)
    big=collections.Counter()
    for c,occ in idx.items():
        ms=set(o[0] for o in occ)
        if len(ms)<2: continue
        if len(ms)>8: big[len(ms)]+=1; continue
        for a in ms:
            for b in ms:
                if a<b: pairs[(a,b)].add(c)
    out=sorted(((len(v),a,b) for (a,b),v in pairs.items()),reverse=True)
    json.dump(out,open('pairs.json','w'))
    print(len(out),'pairs; windows shared by >8 machines:',sum(big.values()))
    for n,a,b in out[:60]: print(n,a,b)
