import sys, json, ctypes, itertools, collections, time
sys.path.insert(0,'/tmp/inv/pm/py')
import phasemap as P
lib=P._lib; assert lib is not None
buf=(ctypes.c_long*16)()
N=int(sys.argv[1])
out=open('/tmp/inv/pm/stats.jsonl','w')
t0=time.time()
lib.clrcnt()
for n,t,K,Z,w,c in P.phases():
    lib.getcnt(buf); cnt=list(buf); lib.clrcnt()
    zr=collections.Counter(); orr=collections.Counter(); zl=collections.Counter()
    for k,g in itertools.groupby(w):
        L=len(list(g))
        if k==0: zr[L%4]+=1; zl[L]+=1
        else: orr[L%4]+=1
    # w ends: last few runs
    tail=" ".join(f"{k}^{len(list(g))}" for k,g in itertools.groupby(w[-60:]))
    out.write(json.dumps({"n":n,"c":c,"len":len(w),"Kmod4":K%4,"cnt":cnt,"zero_mod4":dict(zr),"one_mod4":dict(orr),"zero_lens":dict(zl),"tail":tail})+"\n"); out.flush()
    if n>=N: break
print("done",time.time()-t0)
