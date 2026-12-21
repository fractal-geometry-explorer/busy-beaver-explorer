"""For each key: N synthetic starts with random big counts; group by successor key; fit affine maps (split by residues if needed)."""
import sys, pickle, random, collections, time
from multiprocessing import Pool
import canon, expt
M=sys.argv[1]; K=int(sys.argv[2]); SEQ=sys.argv[3]; N=int(sys.argv[4]); OUT=sys.argv[5]
seq=pickle.load(open(SEQ,'rb')); seq=[s for s in seq if s and not isinstance(s[0],str)]
keys={}
for s in seq: keys.setdefault(s[0],[]).append(s[1])
def job(a):
    key,v=a
    try: r=expt.nxt(M,K,key,v,20000)
    except Exception as e: r=("ERR",repr(e))
    return key,v,r
def gen(key,reals,n,rng):
    nb=sum(1 for x in key[1] if x is None)   # free big counts
    out=[]
    for _ in range(n):
        if reals and rng.random()<0.5:
            base=rng.choice(reals); sc=rng.choice([1,1,2,3,5])
            # scale down huge real vectors keeping ratios
            mx=max(base); f=max(1,mx//rng.randint(2000,20000))
            v=[max(60,x//f+rng.randint(0,47)) for x in base]
        else:
            v=[rng.randint(60,6000) for _ in key[1]]
        # exact (non-free) entries keep their exact values
        v=tuple(e if e is not None else x for e,x in zip(key[1],v))
        out.append((key,v))
    return out
if __name__=="__main__":
    rng=random.Random(1); jobs=[]
    for key,reals in keys.items(): jobs+=gen(key,reals,N,rng)
    t=time.time(); res=[]
    with Pool(3) as p:
        for i,r in enumerate(p.imap_unordered(job,jobs,chunksize=4)):
            res.append(r)
            if i%500==0: print(i,len(jobs),int(time.time()-t),flush=True)
    pickle.dump(res,open(OUT,'wb'))
