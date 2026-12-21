from modctl import *
import sys
C=int(sys.argv[1]); n0=int(sys.argv[2]); rightallowed=eval(sys.argv[3]); leftallowed=eval(sys.argv[4]); single0=int(sys.argv[5])
def nxt(n): return n+1 if n<=C else C+1+((n-C)%3)
def ok_class(q,allowed):
    # allowed: set of exact ints and strings 'b0','b1','b2' for big classes (> C) by residue
    if q<=C: return q in allowed
    return ('b%d'%(q%3)) in allowed
def mk(allowed):
    def step(q,x):
        if q=='B': return 'B' if x==0 else 1
        if q=='ZZ': return None
        if q=='Z': 
            if x==0: return 'ZZ' if single0 else 'Z'
            return 1
        if x==1: return nxt(q)
        if not ok_class(q,allowed): return None
        return 'Z'
    return step
dl=DFA(mk(leftallowed),'B'); dr=DFA(mk(rightallowed),'B'); T=parse(M)
s,left,right=concrete(n0)
st=(s,absside(dl,left),absside(dr,right)); print('start',st, 'left',left[:20],'right',right[:20])
seen,halts,r=run_from(dl,dr,T,[st])
print(r,len(seen),'halts',len(halts))
for h in halts[:6]: print(h)
def path(c):
    out=[]
    while c is not None and c in seen:
        out.append(c); p=seen[c]; c=p[0] if p else None
    return out[::-1]
h=[x for x in halts if not isinstance(x[0],str)]
if h:
    for c in path(h[0][0])[-25:]: print('  ',chr(65+c[0]),'L',c[1],'R',c[2])
