import sys, time
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py/closure')
from runcps import Side, parse, BLANK, M, fmt, path
from collections import defaultdict, deque
def search(k,t,kr=None,maxconf=3_000_000,mod=4,q0=3):
    T=parse(M); L,R=Side(k,t,mod),Side(kr or k,t,mod)
    S={}; usesL,usesR=defaultdict(set),defaultdict(set); q=deque(); t0=time.time()
    def addconf(c,parent):
        if c in S: return
        S[c]=parent; usesL[c[1]].add(c); usesR[c[2]].add(c); q.append(c)
        for v in L.add(c[1]):
            for d in usesL.get(v,()): q.append(d)
        for v in R.add(c[2]):
            for d in usesR.get(v,()): q.append(d)
    addconf((q0,BLANK,BLANK),None); bad=None
    while q:
        c=q.popleft(); st,wl,wr=c
        for x,wr1 in list(R.pops(wr)):
            if st in (0,1) and x==1 and wl==BLANK: bad=(c,x); break
            tr=T[(st,x)]
            if tr is None: continue
            w,d,s2=tr
            if d==1: addconf((s2,L.push(w,wl),wr1),c)
            else:
                r2=R.push(w,wr1)
                for v in R.add(r2):
                    for d2 in usesR.get(v,()): q.append(d2)
                for y,wl1 in list(L.pops(wl)):
                    addconf((s2,wl1,R.push(y,r2)),c)
        if bad: break
        if len(S)>maxconf: return 'LIMIT',S,bad
    print(f"K={k} KR={kr or k} T={t} mod={mod}: {'BAD' if bad else 'CLOSED'} {len(S)} configs {time.time()-t0:.1f}s",flush=True)
    return ('BAD' if bad else 'CLOSED'),S,bad
if __name__=='__main__':
    k,t=int(sys.argv[1]),int(sys.argv[2]); kr=int(sys.argv[3]) if len(sys.argv)>3 else None
    mod=int(sys.argv[4]) if len(sys.argv)>4 else 4
    res,S,bad=search(k,t,kr,mod=mod)
    if bad:
        p=path(S,bad[0]); print(len(p))
        for c in p[-25:]: print('  ',fmt(c))
