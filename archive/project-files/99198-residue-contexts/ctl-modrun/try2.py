from modctl import *
import sys
C=int(sys.argv[1]); n0=int(sys.argv[2])
def nxt(n): return n+1 if n<=C else C+1+((n-C)%3)
def mk(bad):
    def step(q,x):
        if q in ('B','Z'): return q if x==0 else 1
        if x==1: return nxt(q)
        if bad and q%3==2: return None
        return 'Z'
    return step
dl=DFA(mk(1),'B'); dr=DFA(mk(0),'B'); T=parse(M)
s,left,right=concrete(n0)
st=(s,absside(dl,left),absside(dr,right)); print('start',st)
seen,halts,r=run_from(dl,dr,T,[st])
print(r,len(seen),'halts',len(halts))
for h in halts[:6]: print(h)
