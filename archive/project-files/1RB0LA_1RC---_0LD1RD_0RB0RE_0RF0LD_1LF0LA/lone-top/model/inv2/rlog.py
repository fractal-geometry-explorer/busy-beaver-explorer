import sys, random, copy, collections
TR,RS,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:7]]
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/inv/rtest.py').read()
src=src.replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN=1,1,7")
src=src.split("print('real W:'")[0]
src=src.replace("        if s==2 and h==0:\n            if try_jump():","        if s==2 and h==0:\n            LOG()\n            if try_jump():")
N={-1:'m',0:'0',1:'1',2:'2',3:'3'}
STAT=collections.Counter(); SHORT=collections.Counter()
def LOG():
    p=parse_rect()
    if not p: return
    word,d0,tp,zi=p
    if tp!='L': STAT['tp '+tp]+=1
    if R and R[-1][0]==0 and R[-1][1]<=8 and len(R)>1 and R[-2][0]==1:
        n=len(word)+1; STAT[('mk',min(n,7))]+=1
        if n<=5: SHORT[''.join(N[x] for x in word)+'|'+N[d0]+' '+str(R[-1])+str(R[-2])]+=1
exec(src.replace('lastn = -1','lastn = -1',1))
rng=random.Random(RS)
for t in range(TR):
    W=[]
    for p in range(rng.randint(1,NPACK)):
        for j in range(rng.randint(1,KMAX)):
            g=rng.randint(7,GMAX) if rng.random()<0.7 else rng.randint(7,10**rng.randint(3,9))
            W+=[[0,g],[1,6]]
        W+=TAIL
    L=copy.deepcopy(L0); s,h=s0,h0
    R=[list(x) for x in (SEED+W)][::-1]
    res=[]
    for rr in range(4):
        r=step_until_restart(MAXMAC,3); res.append(r[0])
        if r[0]!='restart': break
    STAT[tuple(res)]+=1
print(STAT); print(SHORT.most_common(40))
