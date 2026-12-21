import sys, json
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
seen={}; MAXM=int(float(ARGS[0])); macro=0
while macro<MAXM:
    macro+=1
    if s==2 and h==0:
        if R and R[-1]==[1,6]:
            p=parse_rect()
            if p:
                word,d0,tp,zi=p; key=(tp,tuple(word),d0)
                seen[key]=seen.get(key,0)+1
        if try_jump(): continue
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
json.dump([[k[0],list(k[1]),k[2],v] for k,v in seen.items()],open('realodd.json','w'))
from collections import Counter
C=Counter((k[0],len(k[1])+1,NAME[k[1][0]] if k[1] else '-',NAME[k[2]]) for k in seen)
for k,v in sorted(C.items()): print(v,k)
