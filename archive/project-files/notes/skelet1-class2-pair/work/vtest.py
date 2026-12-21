import random,sys,collections,time
from fastabs import fstep
from absm import normalize
from inv10 import Rof
random.seed(int(sys.argv[1])); res=collections.Counter(); t0=time.time()
while time.time()-t0<float(sys.argv[2]):
    n1=random.randint(1,5)
    C1=[(1,random.randint(2,6),random.randint(2**(n1+1),2**(n1+3)))]  # level above wall2: fresh-ish digits
    C1+=[(random.randint(0,1),random.randint(2,6),random.randint(2**(n1+1),2**(n1+3))) for _ in range(n1-1)]
    R=Rof(C1[::-1])
    f=random.choice([0.25,0.5,1,2,4])
    V=max(1,int(f*(R+1)))
    C2=[(0,random.randint(2,5),random.randint(30,60)) for _ in range(3)]
    it=[(1,1,10**6)]+C1+[(1,1,V)]+C2; a,b=64,63
    it,a,b=normalize(it,a,b)
    out='alive'
    for s in range(4000):
        try: it,a,b,r,k=fstep(it,a,b)
        except Exception as e: out='NI:'+str(e)[:18]; break
        # stop once level above has overflowed: wall1 (index0) touched -> first item changes
        if it[0]!=(1,1,10**6): out='renewed'; break
    res[(f,out)]+=1
for k in sorted(res): print(k,res[k])
