import sys
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0,'.')
from qweight import nxt, round_data, weights, lead
from roundmap import formulas
from potential import mids
import descent
def gains(u):
    xs,mode,ns,new=formulas(u)
    m=mids(u,xs); N=len(ns)
    # final descent start: index after last V
    lastV=u.rfind('V')
    g=[i for i in range(N) if m[i]!='V' and (mode[i+1] if i+1<N else 'A')=='B']
    return sum(1 for i in g if i<lastV), sum(1 for i in g if i>lastV and i<len(u)), len(g)
def f(w):
    out=[]
    u=w
    for d in range(6):
        v=nxt(u)
        if v is None: return out
        if d>=1:
            try: de=float(round_data(u)[2])
            except AssertionError: de=9
            gi,gd,gt=gains(u)
            out.append((d,gi,gd,de,lead(u)))
        u=v
    return out
if __name__=="__main__":
    descent.L=int(sys.argv[1]); ws=[]; descent.gen('',0,ws)
    mx={}; ci=Counter()
    with Pool() as p:
        for o in p.imap_unordered(f,ws,chunksize=2000):
            for d,gi,gd,de,a in o:
                ci[(d,min(gi,3),min(gd,3))]+=1
                k=(d,min(gi,3),min(gd,3)); mx[k]=max(mx.get(k,0),de)
    for k in sorted(ci): print("depth %d inner gains %s descent gains %s: %7d words, max delta_end %.4f"%(k[0],k[1],k[2],ci[k],mx[k]))
