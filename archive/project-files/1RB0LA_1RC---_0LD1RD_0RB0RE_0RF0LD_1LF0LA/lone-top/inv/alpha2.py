# at each turn at the base (state A, head right of base, 0^4), decode the erased counter with generalised Er(n,f)
import sys
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
from collections import Counter
C=Counter(); ex={}; STD={(3,2),(2,2),(3,3),(2,3),(3,4)}; MAXM=int(float(ARGS[0])); macro=0
def rflat(maxlen=3000):
    out=[h]
    for a,b in reversed(R):
        out+= [a]*min(b,maxlen)
        if len(out)>maxlen: break
    return out
def decode(Rf):
    # Rf starts at head: expect [0] + 0^3 then Er'(n,f) = 0^(f-2) 111 0^(n-2) 111 repeated
    if Rf[:4]!=[0,0,0,0]: return None
    i=4; out=[]
    while True:
        j=i
        z1=0
        while j<len(Rf) and Rf[j]==0: z1+=1; j+=1
        if Rf[j:j+3]!=[1,1,1]: break
        j+=3; z2=0
        while j<len(Rf) and Rf[j]==0: z2+=1; j+=1
        if Rf[j:j+3]!=[1,1,1] : break
        if j+3<len(Rf) and Rf[j+3]==1 and z2==0 and z1==0: pass
        out.append((z2+2,z1+2)); i=j+3
        if len(out)>200: break
    return out, Rf[i:i+20]
while macro<MAXM:
    macro+=1
    if s==0 and h==0 and L and L[-1][0]==1 and L[-1][1]==3 and len(L)>1 and L[-2]==[0,2]:
        d=decode(rflat())
        if d:
            ds=d[0]
            if all(n<=6 and f<=6 for n,f in ds):
              for i,x in enumerate(ds):
                key=(x,len(ds)-1-i) if x not in STD else (x,'*')
                C[key]+=1
                if key not in ex: ex[key]=(macro,ds[-8:],d[1][:12])
    if s==2 and h==0 and try_jump(): continue
    t=T[(s,h)]
    if t is None: print('halt'); break
    w,dd,nq=t
    if nq==s:
        a,b=(R,L) if dd==1 else (L,R); cnt=1
        if a and a[-1][0]==h: cnt+=a[-1][1]; a.pop()
        push(b,w,cnt); h=pop1(a); continue
    if dd==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
for k,v in sorted(C.items()): print(k,v,ex[k])
