import sys
from rw import *
def runb(k,maxit=3000):
    R=rules_pre(); d=bad0()
    for it in range(maxit):
        e=onehead_filter(image_union(d,R))
        e=alpha(e,k)
        if contains_start(e): print("k=%d it=%d START reached size %d"%(k,it,e.n()),flush=True); return None
        if same(e,d): print("k=%d FIXPOINT it=%d size %d"%(k,it,d.n()),flush=True); return d
        d=e
        if it%25==0: print(" it",it,"size",d.n(),flush=True)
for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
    r=runb(k)
    if r:
        import pickle; pickle.dump((r.t,r.acc),open('bad_k%d.pkl'%k,'wb')); break
