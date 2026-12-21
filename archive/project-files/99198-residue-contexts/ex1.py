from rm import *
from multiprocessing import Pool
import sys
i=int(sys.argv[1]); m=int(sys.argv[2])
def job(v):
    words=[]
    for j in range(m):
        idx=m-1-j
        words.append(v if idx==i else D(idx)*3+1000+idx)
    st,res=R(words)
    return v,words,res
with Pool(4) as p:
    for v,w,res in p.map(job, range(0, D(i))):
        g=gen(w)
        diff=[ (k,res[k]-g[k]) if isinstance(res[k],int) and k<len(g) else (k,res[k]) for k in range(len(res))] if res else None
        print(v, res, 'gen-diff', [x for x in diff if x[1]!=0] if res and len(res)==len(g) else ('len',len(res) if res else res))
