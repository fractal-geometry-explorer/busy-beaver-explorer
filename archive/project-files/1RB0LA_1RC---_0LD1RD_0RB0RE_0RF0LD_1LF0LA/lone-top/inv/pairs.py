import sys, json
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
from collections import Counter
P=Counter(); MAXM=int(float(ARGS[0])); macro=0; ex={}
def pairs():
    i=len(L)-1
    if i<1 or L[i]!=[1,1] or L[i-1]!=[0,1]: return None
    i-=2; out=[]
    while i>=1 and L[i][0]==1 and L[i][1]<=6 and L[i-1][0]==0 and L[i-1][1]==1 and len(out)<400:
        n=L[i][1]; i-=2
        if i<0 or L[i][0]!=1: break
        f=L[i][1]
        if f>6: break
        if i-1<0 or L[i-1]!=[0,1]: out.append((n,f)); break
        out.append((n,f)); i-=2
    return out
while macro<MAXM:
    macro+=1
    if s==2:
        pp=pairs()
        if pp:
            for x in pp[:-1]:
                if x not in ex: ex[x]=(macro,pp[:8])
                P[x]+=1
        if h==0 and try_jump(): continue
    t=T[(s,h)]
    if t is None: print('halt'); break
    w,d,nq=t
    if nq==s:
        a,b=(R,L) if d==1 else (L,R); cnt=1
        if a and a[-1][0]==h: cnt+=a[-1][1]; a.pop()
        push(b,w,cnt); h=pop1(a); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
for k,v in sorted(P.items()): print(k,v,ex[k])
