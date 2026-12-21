from rm import *
from multiprocessing import Pool
import sys
W3=3*D(3)+500; 
def job(a):
    t3,t2,v=a
    st,res=R([W3,t3,t2,v],maxsteps=10**10)
    return a,st,res
args=[(t3,t2,v) for t3 in (1000,1001,1002,1003, 33,34,35,36, 5,6,7,8) for t2 in range(0,40) for v in range(3)]
with Pool(4) as p:
    for a,st,res in p.imap(job,args,chunksize=8):
        t3,t2,v=a
        print(a, st if res is None else res, flush=True)
