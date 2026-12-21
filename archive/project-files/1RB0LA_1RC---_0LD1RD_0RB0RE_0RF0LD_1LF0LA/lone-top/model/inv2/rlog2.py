import sys, random, copy, collections
TR,RS,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:7]]
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/inv/rtest.py').read()
src=src.replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN=1,1,7")
src=src.split("print('real W:'")[0]
src=src.replace("        if s==2 and h==0:\n            if try_jump():","        if s==2 and h==0:\n            LOG()\n            if try_jump():")
N={-1:'m',0:'0',1:'1',2:'2',3:'3'}
STAT=collections.Counter(); PAT=collections.Counter(); EX={}
def LOG():
    p=parse_rect()
    if not p: return
    word,d0,tp,zi=p
    if tp=='D2':
        # runs from the 0-run after base outwards (towards wall), up to 12 runs
        runs=[tuple(x) for x in L[max(0,zi-12):zi+1]][::-1]
        key=tuple((a,b if b<20 else 'big') for a,b in runs)
        PAT[key]+=1
        if key not in EX: EX[key]=''.join(N[x] for x in word)+'|'+N[d0]
exec(src)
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
print(STAT)
for k,v in PAT.most_common(30): print(v,EX[k],k)
