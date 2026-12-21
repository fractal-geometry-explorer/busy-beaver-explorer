"""BFS over canonical keys with synthetic experiments, until no new successor keys.
usage: python3 explore.py MACHINE K SEQ.pkl N OUT.pkl [ROUNDS]"""
import sys, pickle, random, time
from multiprocessing import Pool
import canon, expt
from hacc import SMALL
M=sys.argv[1]; K=int(sys.argv[2]); SEQ=sys.argv[3]; N=int(sys.argv[4]); OUT=sys.argv[5]; ROUNDS=int(sys.argv[6]) if len(sys.argv)>6 else 30
def job(a):
    key,v=a
    try: r=expt.nxt(M,K,key,v,20000)
    except Exception as e: r=("ERR",repr(e))
    return key,v,r
def rnd(rng):
    u=rng.random()
    if u<0.4: return rng.randint(SMALL,44)
    if u<0.7: return rng.randint(44,300)
    return rng.randint(300,5000)
def gen(key,n,rng):
    return [(key,tuple(e if e is not None else rnd(rng) for e in key[1])) for _ in range(n)]
if __name__=="__main__":
    seq=pickle.load(open(SEQ,'rb')); todo=[]; done=set()
    for s in seq:
        if s and not isinstance(s[0],str) and s[0] not in done: done.add(s[0]); todo.append(s[0])
    rng=random.Random(7); res=[]; t=time.time()
    with Pool(4) as p:
        for rd in range(ROUNDS):
            if not todo: break
            jobs=[j for k in todo for j in gen(k,N,rng)]; todo=[]
            out=p.map(job,jobs,chunksize=8)
            res+=out
            for key,v,r in out:
                if r and not isinstance(r[0],str) and r[0] not in done: done.add(r[0]); todo.append(r[0])
            bad=sum(1 for _,_,r in out if r is None or isinstance(r[0],str))
            print("round",rd,"jobs",len(jobs),"bad",bad,"new keys",len(todo),"total keys",len(done),int(time.time()-t),flush=True)
            pickle.dump(res,open(OUT,'wb'))
