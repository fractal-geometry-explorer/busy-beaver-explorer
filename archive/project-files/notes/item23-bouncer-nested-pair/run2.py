import sys, pds, itertools, time
tm=sys.argv[1]; K=int(sys.argv[2]); states=sys.argv[3]
m=pds.Machine(tm)  # wall left = original left; stack = left side, any word; far = right side blank-initial
edges=[('S','0','S'),('S','1','S'),('S','W','F')]
for q in states:
    t=time.time()
    starts=[(q, ['0'*K], edges)]
    rel,ev,halts=pds.poststar(m,K,starts)
    nctl=len({(p[1],p[2]) for (p,g,qq) in rel if p[0]=='c'})
    print(q,'K',K,'halt' if halts else 'NOHALT', len(rel), nctl, round(time.time()-t,1), flush=True)
