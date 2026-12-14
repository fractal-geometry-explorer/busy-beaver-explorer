import sys
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0,'.')
from qweight import nxt, round_data, pad
import descent
def feats(u):
    lastV=u.rfind('V'); h=0; psi=F(0); P=F(0); desc=F(0)
    for i,c in enumerate(u):
        if c!='V':
            w=F(1,2**h)
            if i<lastV:
                psi+=w
                if u[i-1]=='V': P+=w
            else: desc+=w
        h+=1 if c=='V' else -1
    H=h  # final height (unclosed)
    try: de=round_data(u)[2]
    except AssertionError: de=F(9)
    return float(psi),float(P),float(desc),H,float(de)
def f(w):
    out=[]; u=w
    for d in range(6):
        if d>=1: out.append((d,)+feats(u))
        u=nxt(u)
        if u is None: break
    return out
if __name__=="__main__":
    descent.L=int(sys.argv[1]); ws=[]; descent.gen('',0,ws)
    mx={}
    with Pool() as p:
        for o in p.imap_unordered(f,ws,chunksize=2000):
            for d,psi,P,desc,H,de in o:
                m=mx.setdefault(d,[0,0,0,0,0])
                for k,v in enumerate((psi,P,psi+P,de, psi+P if de>=0.5 else 0)): m[k]=max(m[k],v)
    for d in sorted(mx): print("depth",d,"max Psi %.4f  P %.4f  Psi+P %.4f  delta_end %.4f  Psi+P when delta>=1/2: %.4f"%tuple(mx[d]))
