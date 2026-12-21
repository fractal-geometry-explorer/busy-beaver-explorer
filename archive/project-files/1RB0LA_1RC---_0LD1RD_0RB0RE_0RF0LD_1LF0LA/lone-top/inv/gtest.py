# random counters with one generalised digit (n,f) in the low window; run increments; check normalisation + value
import sys, random, copy
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
rng=random.Random(int(ARGS[0])); N=int(ARGS[1])
STDP={(3,2):-1,(2,2):0,(3,3):1,(2,3):2,(3,4):3}
def val(nf): n,f=nf; return 2*(f-2)-(n-2)
from collections import Counter
C=Counter()
for t in range(N):
    while True:
        k=rng.randint(2,8); ws=[rng.choice([-1,0,1,2,2]) for _ in range(k)]
        d0=rng.choice([0,1,2,3]); lowc=3 if d0 in (2,3) else d0
        if ok_scan(ws+[lowc]): break
    pairs=[RL[d] for d in ws]  # (a,b) = (near,far)
    pos=rng.randint(0,min(3,k-1)); W=rng.choice([(4,2),(4,3),(4,4),(5,4),(2,4),(5,2),(5,3)])
    pairs[k-1-pos]=W
    v0=sum(val(p)*4**(k-i) for i,p in enumerate(pairs))+d0
    LL=[]; push(LL,1,30); push(LL,0,2); push(LL,1,3)
    for (a,b) in pairs: push(LL,0,1); push(LL,1,b); push(LL,0,1); push(LL,1,a)
    a,b=RL[d0]; push(LL,0,1); push(LL,1,b); push(LL,0,1); push(LL,1,a)
    push(LL,0,1); push(LL,1,1)
    L=LL; R=[[0,60]]; s=2; h=pop1(R)
    res='timeout'; steps=0
    for i in range(400000):
        if s==2 and i>0:
            p=parse_rect()
            if p is not None and len(p[0])+1>=k:
                word,dd0,tp,zi=p
                used=60-(sum(b for a,b in R)+(1 if h==0 else 0))
                if used>=8 and used%2==0:
                    v1=sum(x*4**(len(word)-i) for i,x in enumerate(word))+dd0
                    res=('ok' if v1==v0+used//2 else 'val %d vs %d'%(v1,v0+used//2)); break
        tt=T[(s,h)]
        if tt is None: res='HALT'; break
        w,d,nq=tt
        if d==1: push(L,w,1); h=pop1(R)
        else: push(R,w,1); h=pop1(L)
        s=nq
    C[(W,pos,res if res in ('ok','HALT','timeout') else 'valbad')]+=1
    if res not in ('ok',): print(t,W,pos,ws,d0,res)
for k,v in sorted(C.items(),key=str): print(k,v)
