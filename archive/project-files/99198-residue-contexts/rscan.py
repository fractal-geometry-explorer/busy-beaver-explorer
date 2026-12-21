from rm import *
from multiprocessing import Pool
import random,sys
m=int(sys.argv[1]); N=int(sys.argv[2]); seed=int(sys.argv[3])
def pick(rng,i):
    r=rng.random(); d=D(i)
    if r<0.35: return rng.randint(0,12)
    if r<0.6: return max(0,d+rng.randint(-12,12))
    if r<0.8: return rng.randint(0,2*d+5)
    return max(0,2*d+rng.randint(-12,12))
def job(s):
    rng=random.Random(s)
    mm=rng.randint(1,m)
    ws=[pick(rng,mm-1-j) for j in range(mm)]
    st,res=R(ws,maxsteps=3*10**9)
    return ws,st,res
cnt={}
with Pool(4) as p:
    for ws,st,res in p.imap_unordered(job, range(seed,seed+N),chunksize=4):
        key='list' if res is not None else st.split()[0]
        cnt[key]=cnt.get(key,0)+1
        if key=='HALT': print('HALT',ws,st,flush=True)
        elif key=='MAX': print('MAX',ws,flush=True)
        elif res is not None and any(not isinstance(x,int) for x in res): print('ODD',ws,res,flush=True)
print(cnt)
