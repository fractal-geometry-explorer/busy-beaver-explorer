"""Accelerated simulator: whole cycles of the lowest k standard walls at once (memoized additive gap deltas, used only
when no gap can reach 0 on the way), with hybrid.sweep (exact, window simulation) for every other sweep.

usage: python3 accel.py STATE.json MINUTES    runs from the saved state (or from step 5,477) and saves it again; the
log STATE.json.log has one line per round (overflow) and per collision. 20 minutes: about 1,000 rounds."""
import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hybrid as hyb
SI={'1001':0,'1001100':1,'100110':2,'10011':3,'10010':4,'0':5}
SW={v:k for k,v in SI.items()}
MEMO={}
def compose(a,b):
    Sa,da,ma,na=a; Sb,db,mb,nb=b
    L=max(len(da),len(db)); da=da+(0,)*(L-len(da)); ma=ma+(0,)*(L-len(ma)); db=db+(0,)*(L-len(db)); mb=mb+(0,)*(L-len(mb))
    return (Sb, tuple(x+y for x,y in zip(da,db)), tuple(min(x,dx+y) for x,dx,y in zip(ma,da,mb)), na+nb)
def one(k,S):
    """one sweep bouncing at wall k (1-based) of states S (walls 1..k-1 are 3)."""
    d=[0]*(k+1); d[0]+=1
    s=S[k-1]; S=[4]*(k-1)+[None]
    if s==5: d[k-1]-=1; S[k-1]=0
    elif s==0: d[k]-=1; S[k-1]=1
    elif s in (1,2): S[k-1]=s+1
    elif s==4: d[k-1]+=1; d[k]-=1; S[k-1]=0
    else: raise ValueError
    d=tuple(d); return (tuple(S), d, tuple(min(0,x) for x in d), 1)
def M(k,S):
    S=tuple(S)
    if all(x==3 for x in S): return (S,(0,)*(k+1),(0,)*(k+1),0)
    key=(k,S)
    if key in MEMO: return MEMO[key]
    if len(MEMO)>300000: MEMO.clear()
    res=(S,(0,)*(k+1),(0,)*(k+1),0); cur=S
    while True:
        low=M(k-1,cur[:k-1]); res=compose(res,low); cur=low[0]+(cur[k-1],)
        if cur[k-1]==3: break
        o=one(k,cur); res=compose(res,o); cur=o[0]
    res=(cur,)+res[1:]
    MEMO[key]=res; return res
import time, json
def run(g0,toks,maxsweeps,log=print, maxrounds=10**9, n=0, rounds=0, seen=None, tmax=1e18, stats=None):
    seen={} if seen is None else seen; t0=time.time()
    while n<maxsweeps and rounds<maxrounds and time.time()-t0<tmax:
        k=0
        while k<len(toks)-1 and toks[k][0] in SI: k+=1
        done=False
        for kk in range(k,0,-1):
            S=[SI[t[0]] for t in toks[:kk]]
            Sf,d,m,c=M(kk,S)
            if c==0: break
            gaps=[g0]+[t[1] for t in toks[:kk]]
            if g0+m[0]>=0 and all(gaps[i]+m[i]>=1 for i in range(1,kk+1)):
                g0+=d[0]
                for i in range(kk): toks[i]=[SW[Sf[i]],toks[i][1]+d[i+1]]
                n+=c; done=True; break
        if done: continue
        if stats is not None:
            for i,(t,g) in enumerate(toks):
                if t not in SI and t!='100':
                    lg=g0 if i==0 else toks[i-1][1]
                    e=stats.setdefault(t,[10**30,10**30,0]); e[0]=min(e[0],lg); e[1]=min(e[1],g); e[2]+=1
        ncomp=sum(1 for t in toks if t[0] not in SI and t[0]!='100')
        r=hyb.sweep(g0,toks)
        if isinstance(r,str): log('STOP',r,'after',n,'sweeps'); return g0,toks,n,rounds,seen
        if sum(1 for t in r[1] if t[0] not in SI and t[0]!='100')>ncomp:
            for i,t in enumerate(r[1]):
                if t[0] not in SI and t[0]!='100':
                    lg=r[0] if i==0 else r[1][i-1][1]
                    log('collision',rounds,i,len(r[1]),t[0],lg,t[1])
        for t in r[1]:
            if t[0] not in SI and t[0]!='100':
                if t[0] not in seen: seen[t[0]]=rounds; log('new word',t[0],'round',rounds,'sweep',n)
        if r[0]==0 and r[1][0][0]=='1001' and len(r[1])>=1:
            rounds+=1
            log('round',rounds,'t=%.0f'%(time.time()-t0),'sweep',n,'walls',len(r[1]),' '.join(('%s:%d'%(t[0],t[1])) for t in r[1]))
        g0,toks=r; n+=1
    return g0,toks,n,rounds,seen
if __name__=='__main__':
    # usage: accel.py STATE.json MINUTES   (creates the state from step 5,477 if missing)
    import os
    path=sys.argv[1]; mins=float(sys.argv[2])
    if os.path.exists(path):
        d=json.load(open(path)); g0,toks,n,rounds,seen,stats=d['g0'],d['toks'],d['n'],d['rounds'],d['seen'],d['stats']
    else:
        g0,toks=hyb.norm('1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100101000100010001000100010001000100010001001')
        n=rounds=0; seen={}; stats={}
    out=open(path+'.log','a')
    def log(*a): print(*a,file=out,flush=True)
    g0,toks,n,rounds,seen=run(g0,toks,10**400,log=log,n=n,rounds=rounds,seen=seen,tmax=mins*60,stats=stats)
    tmp=path+'.tmp'; json.dump({'g0':g0,'toks':toks,'n':n,'rounds':rounds,'seen':seen,'stats':stats},open(tmp,'w')); os.replace(tmp,path)
    print('rounds',rounds,'walls',len(toks))
