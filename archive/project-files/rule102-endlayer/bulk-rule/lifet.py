import pickle,functools,sys
from g import *
sys.setrecursionlimit(10000)
seen=pickle.load(open('bfs300000.pkl','rb'))
has=lambda t:(1,0) in t
@functools.lru_cache(None)
def L(t,d=0):
    if not has(t) or d>30: return 0
    U=M.G(t); best=0
    for y in (0,1):
        u=split(U,y)
        best=max(best,L(u,d+1))
    return 1+best
r=[(L(t),fmt(t)) for t in seen if has(t)]
r.sort(reverse=True); print(r[:10])
