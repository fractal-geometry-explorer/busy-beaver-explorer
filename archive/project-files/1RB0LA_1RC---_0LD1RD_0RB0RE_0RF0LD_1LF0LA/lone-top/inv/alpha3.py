# random climb configs (ftest generator) ; at every turn at the base decode the pass input with generalised Er
import sys, random, copy
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
exec(open('ftest.py').read().split("for t in range(TR):")[0].split("rng=random.Random(RS); bad=0")[1])
exec(open('alpha2.py').read().split("while macro<MAXM:")[0].split("C=Counter()")[1].join(["C=Counter()",""]) if False else "")
from collections import Counter
STD={(3,2),(2,2),(3,3),(2,3),(3,4)}
def rflat(maxlen=3000):
    out=[h]
    for a,b in reversed(R):
        out+= [a]*min(b,maxlen)
        if len(out)>maxlen: break
    return out
def decode(Rf):
    if Rf[:4]!=[0,0,0,0]: return None
    i=4; out=[]
    while True:
        j=i; z1=0
        while j<len(Rf) and Rf[j]==0: z1+=1; j+=1
        if Rf[j:j+3]!=[1,1,1]: break
        j+=3; z2=0
        while j<len(Rf) and Rf[j]==0: z2+=1; j+=1
        if Rf[j:j+3]!=[1,1,1]: break
        out.append((z2+2,z1+2)); i=j+3
        if len(out)>200: break
    return out
rng=random.Random(int(ARGS[0])); TR=int(ARGS[1]); MAXM=int(float(ARGS[2]))
C=Counter(); ex={}; halts=0
for t in range(TR):
    while True:
        n=rng.randint(2,12); digs=[rng.choice([-1,0,1,2,2,3]) for _ in range(n)]
        d0=digs[-1]; lowc=3 if d0 in (2,3) else d0
        if d0!=-1 and ok_scan(digs[:-1]+[lowc]): break
    W=[]
    for p in range(rng.randint(1,3)):
        for j in range(rng.randint(1,4)): W+=[[0,rng.choice([rng.randint(7,15),rng.randint(7,60)])],[1,6]]
        W+=TAIL
    g=rng.randint(0,15)
    Rt=([[0,g]] if g else [])+[[1,6]]+W
    M=[]
    for a,b in Rt:
        if M and M[-1][0]==a: M[-1][1]+=b
        else: M.append([a,b])
    L=mkL(rng.randint(9,40),digs); R=[list(x) for x in M][::-1]; s=2; h=pop1(R)
    macro=0
    while macro<MAXM:
        macro+=1
        if s==0 and h==0 and L and L[-1]==[1,3] and len(L)>1 and L[-2]==[0,2]:
            d=decode(rflat())
            if d and all(a<=8 and b<=8 for a,b in d):
                for i,x in enumerate(d):
                    if x not in STD:
                        key=(x,len(d)-1-i); C[key]+=1
                        if key not in ex: ex[key]=(t,macro,d[-6:])
        tt=T[(s,h)]
        if tt is None: halts+=1; break
        w,dd,nq=tt
        if dd==1: push(L,w,1); h=pop1(R)
        else: push(R,w,1); h=pop1(L)
        s=nq
print('halts',halts)
for k,v in sorted(C.items(),key=str): print(v,k,ex[k])
