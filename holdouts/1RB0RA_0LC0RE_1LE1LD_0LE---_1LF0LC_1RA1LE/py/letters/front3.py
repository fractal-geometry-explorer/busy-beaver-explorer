"""front2 in one pass: run the front with every B-call answered E; at the start of B-call n+1 (for every n < NMAX)
answer C instead in a copy and explore all clean answers to the next phase start (front.explore)."""
import sys,collections
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from front import explore
from call import T
NMAX=int(sys.argv[1])
f=[0,1,0]; p=0; st=4; n=0; out=collections.Counter(); sizes=collections.Counter()
while n<NMAX:
    if p<0: f=[0]+f; p=0
    if p>=len(f):
        assert st==1
        res,m=explore(tuple(f),len(f)-1,2)
        out[tuple(sorted(res))]+=1; sizes[m]+=1
        if set(res)!={'phase'}: print(n,dict(res))
        n+=1; p=len(f)-1; st=4; continue
    r=T.get((st,f[p]))
    assert r is not None
    f[p]=r[0]; p+=r[1]; st=r[2]
print(out); print('explored states per n: max',max(sizes),'front length',len(f))
