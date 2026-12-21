# test: RecT(l0, ctr, 0 1^6 0 X) reaches RecT(l0', ctr', 1^6 X) with (l0',ctr') = result of one increment on 0 0
import sys, random, copy
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
exec(open('ftest.py').read().split("for t in range(TR):")[0].split("rng=random.Random(RS); bad=0")[1])
rng=random.Random(int(ARGS[0])); N=int(ARGS[1])
def run_to_rect(Rinit, maxs=10**6, want=None):
    global L,R,s,h
    R=[list(x) for x in Rinit][::-1]; s=2; h=pop1(R)
    for i in range(maxs):
        if i>0 and s==2:
            p=parse_rect()
            if p is not None:
                rp=[[h,1]]+[list(x) for x in R[::-1]]
                # normalize
                M=[]
                for a,b in rp:
                    if M and M[-1][0]==a: M[-1][1]+=b
                    else: M.append([a,b])
                if want(M): return p, copy.deepcopy(L), M
        t=T[(s,h)]
        if t is None: return 'HALT',None,None
        w,d,nq=t
        if d==1: push(L,w,1); h=pop1(R)
        else: push(R,w,1); h=pop1(L)
        s=nq
    return 'TIMEOUT',None,None
ok=0; bad=0; kinds={}
for t in range(N):
    while True:
        n=rng.randint(1,9); digs=[rng.choice([-1,0,1,2,2,3]) for _ in range(n)]
        d0=digs[-1]; ws=digs[:-1]; lowc=3 if d0 in (2,3) else d0
        if d0!=-1 and ok_scan(ws+[lowc]): break
    w=rng.randint(9,50); X=[[0,7],[1,6],[0,9]]
    L=mkL(w,digs); A=run_to_rect([[0,2]]+X, want=lambda M: len(M)>0 and M[0]==[0,7])
    L=mkL(w,digs); B=run_to_rect([[0,1],[1,6],[0,1]]+X, want=lambda M: len(M)>1 and M[0]==[1,6] and M[1]==[0,7])
    k=NAME[d0]
    if A[0] in ('HALT','TIMEOUT') or B[0] in ('HALT','TIMEOUT'): res='fail'
    else: res = 'same' if (A[1]==B[1] and A[0]==B[0]) else 'diff'
    kinds[(k,res)]=kinds.get((k,res),0)+1
print(kinds)
