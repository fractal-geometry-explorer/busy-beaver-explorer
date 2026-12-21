# random restart-tape test for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA
# usage: rtest.py TRIALS SEED GMIN GMAX KMAX NPACK MAXMACRO
import sys, random, copy
TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]
TM='1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'
src='/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/jumpsim.py'
sys.argv=['jumpsim.py',TM,'0']
exec(open(src).read().split('lastn = -1')[0])
TAIL=[[0,6],[1,9],[0,1],[1,7]]
SEED=[[0,6],[1,6]]+TAIL
def step_until_restart(maxm, lastn0):
    """advance global sim until n goes 2->3; return ('restart',macro) / ('halt'/'crit'/'timeout')"""
    global s,h,lastn
    lastn=lastn0; macro=0
    while macro<maxm:
        macro+=1
        if s==2 and h==0:
            if try_jump():
                word,d0,tp,zi=parse_rect(); n=len(word)+1
                if lastn==2 and n==3: return ('restart',macro)
                lastn=n; continue
        t=T[(s,h)]
        if t is None: return ('halt',macro)
        if s==2 and h==1 and R and R[-1][0]==0 and R[-1][1]==1 and len(R)>=2: return ('crit',macro)
        w,d,nq=t
        if nq==s:
            a,b=(R,L) if d==1 else (L,R); cnt=1
            if a and a[-1][0]==h: cnt+=a[-1][1]; a.pop()
            elif not a and h==0: return ('runaway',macro)
            push(b,w,cnt); h=pop1(a); continue
        if d==1: push(L,w,1); h=pop1(R)
        else: push(R,w,1); h=pop1(L)
        s=nq
    return ('timeout',macro)
# reach first real restart
r=step_until_restart(10**6,-1); assert r[0]=='restart',r
L0=copy.deepcopy(L); s0,h0=s,h
print('first restart: state',s0,'head',h0,'L',L0[-12:],'R(top first)',R[::-1][:8])
def parseW(Rt):
    """Rt top-first list of runs. returns list of packets [[g1..gk],...] or None; must start with SEED"""
    if [list(x) for x in Rt[:6]]!=SEED: return None,'seed'
    i=6; packs=[]
    while i<len(Rt):
        gs=[]
        while True:
            if i>=len(Rt) or Rt[i][0]!=0: return None,('gap expected',i)
            g=Rt[i][1]
            if g==6 and i+3<len(Rt) and [list(x) for x in Rt[i:i+4]]==TAIL and gs:
                i+=4; break
            if g<7: return None,('small gap',g,i)
            gs.append(g); i+=1
            if i>=len(Rt): return None,('ends in gap',)  # blank after gap -> treat end
            if Rt[i]!=[1,6]: return None,('marker expected',Rt[i],i)
            i+=1
        packs.append(gs)
    return packs,'ok'
print('real W:',parseW(R[::-1])[1])
rng=random.Random(RSEED)
bad=0
for t in range(TRIALS):
    W=[]
    for p in range(rng.randint(1,NPACK)):
        k=rng.randint(1,KMAX)
        for j in range(k):
            g=rng.randint(GMIN,GMAX) if rng.random()<0.8 else rng.randint(GMIN,10**rng.randint(3,9))
            W+=[[0,g],[1,6]]
        W+=TAIL
    L=copy.deepcopy(L0); s,h=s0,h0
    R=[list(x) for x in (SEED+W)][::-1]
    out=[]
    for rr in range(6):
        res=step_until_restart(MAXMAC,3)
        if res[0]!='restart': out.append(res); break
        pw,why=parseW(R[::-1])
        same_left = L==L0 and (s,h)==(s0,h0)
        out.append((res[1],why if pw is None else len(pw),'L=' if same_left else 'Ldiff'))
        if pw is None or not same_left: break
    ok=all(len(o)==3 and o[2]=='L=' and isinstance(o[1],int) for o in out) or (out and out[-1][0]=='timeout' and all(len(o)==3 for o in out[:-1]))
    if not ok: bad+=1
    print(t,'packs',sum(1 for x in W if x==[1,9]),'->',out,flush=True)
print('bad',bad,'of',TRIALS)
