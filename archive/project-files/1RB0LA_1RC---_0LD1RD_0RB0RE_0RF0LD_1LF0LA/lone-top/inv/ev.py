# ev.py SEED N PREFIX : run RecT(wall, random counter, PREFIX ++ SENT) to first RecT whose right side ends with SENT intact
# and starts with a 1-run or 0-run; print l0 change, counter change, consumed/produced right prefix.
import sys, random, copy
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
exec(open('ftest.py').read().split("for t in range(TR):")[0].split("rng=random.Random(RS); bad=0")[1])
rng=random.Random(int(ARGS[0])); N=int(ARGS[1]); PRE=eval(ARGS[2]); D0S=eval(ARGS[3]) if len(ARGS)>3 else None
SENT=[[1,6],[0,20],[1,6],[0,20],[1,6],[0,50]]
STOP=eval(ARGS[4]) if len(ARGS)>4 else (lambda P: True)
import json, os
ALL=os.environ.get("ALL")
FIX=json.load(open(ARGS[5])) if len(ARGS)>5 else None
if FIX is not None: N=len(FIX)
def norm(rp):
    M=[]
    for a,b in rp:
        if b==0: continue
        if M and M[-1][0]==a: M[-1][1]+=b
        else: M.append([a,b])
    return M
def rs(M): return ' '.join(('0' if a==0 else '1')+('^%d'%b if b>1 else '') for a,b in M)
from collections import Counter
C=Counter(); ex={}
for t in range(N):
    while True:
        if FIX is not None:
            tp_,ws,d0,_c=FIX[t]; digs=ws+[d0]; n=len(digs); break
        n=rng.randint(1,9); digs=[rng.choice([-1,0,1,2,2,3]) for _ in range(n)]
        d0=digs[-1]; ws=digs[:-1]; lowc=3 if d0 in (2,3) else d0
        if d0!=-1 and ok_scan(ws+[lowc]) and (D0S is None or d0 in D0S): break
    w=rng.randint(9,40)
    L=mkL(w,digs); L0c=copy.deepcopy(L)
    Rinit=norm(PRE+SENT); R=[list(x) for x in Rinit][::-1]; s=2; h=pop1(R)
    res=('timeout',)
    for i in range(200000):
        if i>0 and s==2:
            p=parse_rect()
            if p is not None:
                M=norm([[h,1]]+[list(x) for x in R[::-1]])
                # find SENT suffix
                k=len(M)-3
                if k>=0 and M[k:]==SENT[-3:] and len(p[0])+1>=n and (M[0][0]==0 or M[0][1]>=6) and STOP(M[:k]):
                    pre=M[:k]
                    word,dd0,tp,zi=p
                    lo=L[:zi+1]
                    val=lambda ds: sum(x*4**i for i,x in enumerate(ds[::-1]))
                    lc=3 if dd0 in (2,3) else dd0
                    res=('dv=%d'%(val(word+[dd0])-val(digs)), 'okscan=%s'%ok_scan(word+[lc]), NAME[d0],''.join(NAME[x] for x in ws),'->',''.join(NAME[x] for x in word),NAME[dd0],tp,'l0:',str(lo[-3:]),'r:',rs(pre))
                    break
                if k<0 or M[-3:]!=SENT[-3:]: res=('sent-broken',); break
        tt=T[(s,h)]
        if tt is None: res=('HALT',NAME[d0],''.join(NAME[x] for x in ws)); break
        ww,d,nq=tt
        if d==1: push(L,ww,1); h=pop1(R)
        else: push(R,ww,1); h=pop1(L)
        s=nq
    key=(res[0],res[1],res[2],res[-1]) if len(res)>2 else res
    if FIX is not None or ALL: print(res)
    C[key]+=1; ex.setdefault(key,[]).append(res)
for k,v in sorted(C.items(), key=lambda x:str(x)):
    print(v,k); [print('    ',' '.join(map(str,e))) for e in ex[k][:4]]
