import sys
def parse(t):
    m={}
    for i,row in enumerate(t.split("_")):
        for x in range(2):
            p=row[3*x:3*x+3]
            m[(i,x)]=None if p[0]=='-' else (int(p[0]),1 if p[1]=='R' else -1,ord(p[2])-65)
    return m
def back(tm,state,pat,maxdepth=200,maxnodes=10**6):
    m=parse(tm)
    start=(state,tuple(sorted(pat.items())))
    frontier={start}; seen=set()
    for depth in range(maxdepth):
        new=set()
        for (s,T) in frontier:
            T=dict(T)
            # initial config check: state A, all cells 0 ... only at depth>=0
            if s==0 and all(v==0 for v in T.values()):
                return ('reach_init',depth)
            for (q,r),tr in m.items():
                if tr is None: continue
                w,d,ns=tr
                if ns!=s: continue
                p=-d
                if T.get(p,w)!=w: continue
                T2=dict(T); T2[p]=r
                T3={k-p:v for k,v in T2.items()}
                key=(q,tuple(sorted(T3.items())))
                if key in seen: continue
                seen.add(key); new.add(key)
        frontier=new
        if not frontier: return ('dead',depth)
        if len(seen)>maxnodes: return ('toobig',depth,len(frontier))
    return ('depth',maxdepth,len(frontier))
if __name__=='__main__':
    tm=sys.argv[1]; st=ord(sys.argv[2])-65
    pat={int(k):int(v) for k,v in (a.split(':') for a in sys.argv[3:])}
    print(back(tm,st,pat))
