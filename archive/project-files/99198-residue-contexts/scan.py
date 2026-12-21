from rm import *
from multiprocessing import Pool
import itertools,sys
m=int(sys.argv[1]); hi=int(sys.argv[2]); ms=int(float(sys.argv[3]))
def job(ws):
    st,res=R(list(ws),maxsteps=ms)
    return ws,st,res
cnt={}
with Pool(4) as p:
    for ws,st,res in p.imap_unordered(job, itertools.product(range(hi),repeat=m),chunksize=50):
        key='list' if res is not None else st.split()[0]
        if res is not None and any(not isinstance(x,int) for x in res): key='ODD'
        cnt[key]=cnt.get(key,0)+1
        if key not in ('list','BOUNCER'): print(key,ws,st,res,flush=True)
print(m,hi,cnt,flush=True)
