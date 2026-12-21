# random climb-phase configs: 0inf 1^w [lone counter] C> 0^g W ; run to next restart, check restart grammar
import sys, random, copy
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
TR,RS,MAXMAC2=int(ARGS[0]),int(ARGS[1]),int(float(ARGS[2]))
rng=random.Random(RS); bad=0
def mkL(w,digs_top_first):
    LL=[]; push(LL,1,w); push(LL,0,2); push(LL,1,3)
    for d in digs_top_first:
        a,b=RL[d]; push(LL,0,1); push(LL,1,b); push(LL,0,1); push(LL,1,a)
    push(LL,0,1); push(LL,1,1); return LL
for t in range(TR):
    while True:
        n=rng.randint(2,16); digs=[rng.choice([-1,0,1,2,2,3]) for _ in range(n)]
        d0=digs[-1]; ws=digs[:-1]
        lowc=3 if d0 in (2,3) else d0
        if d0!=-1 and ok_scan(ws+[lowc]): break
    w=rng.choice([rng.randint(9,60),rng.randint(9,10**6)])
    g=rng.choice([0,1,2,3,rng.randint(0,40),rng.randint(0,10**6)])
    W=[]
    for p in range(rng.randint(0,3)):
        for j in range(rng.randint(1,4)): W+=[[0,rng.choice([rng.randint(7,40),rng.randint(7,10**5)])],[1,6]]
        W+=TAIL
    # first item: gap g then a marker or tail, or blank
    first=rng.choice(['marker','tail','blank']) if W else rng.choice(['marker','tail','blank'])
    Rt=[[0,g]] if g>0 else []
    if first=='marker': Rt+=[[1,6]]
    elif first=='tail': Rt=[[0,g+6]] if False else Rt; Rt+= ([[0,6]] if g==0 else [])+TAIL[1:] if first=='tail' else []
    Rt+= W if first!='blank' else []
    # merge adjacent zero runs
    M=[]
    for a,b in Rt:
        if b<=0: continue
        if M and M[-1][0]==a: M[-1][1]+=b
        else: M.append([a,b])
    while M and M[-1][0]==0: M.pop()
    L=mkL(w,digs); s,h=2,0
    R=[list(x) for x in M][::-1]
    if R and R[-1][0]==0:
        R[-1][1]-=1; h=0
        if R[-1][1]==0: R.pop()
    elif R: h=pop1(R)
    res=step_until_restart(MAXMAC2,len(digs))
    out=[res]
    if res[0]=='restart':
        pw,why=parseW(R[::-1]); out.append(why if pw is None else len(pw)); out.append(L==L0 and (s,h)==(s0,h0))
    okk = res[0]=='timeout' or (res[0]=='restart' and out[2] and isinstance(out[1],int))
    if not okk: bad+=1; print('BAD',t)
    print(t,'n',n,'w',w,'g',g,first,'packs',sum(1 for x in W if x==[1,9]),'->',out,flush=True)
print('bad',bad,'of',TR)
