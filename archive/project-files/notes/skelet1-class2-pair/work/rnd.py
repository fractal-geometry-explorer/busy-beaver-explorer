import random,sys,collections,time
from fastabs import fstep
from absm import normalize
from absrle import fmtI
random.seed(int(sys.argv[1])); NI=collections.Counter(); ex={}; t0=time.time(); runs=0
def rd(): return (random.randint(0,1),random.randint(1,4),random.randint(1,5))
while time.time()-t0<float(sys.argv[2]):
    it=[]
    for _ in range(random.randint(1,4)):
        it+=[(1,1,random.randint(1,6))]+[rd() for _ in range(random.randint(0,3))]
    a,b=random.randint(1,4),random.randint(1,4)
    try: it,a,b=normalize(it,a,b)
    except Exception: continue
    st0=fmtI(it,a,b); runs+=1
    for s in range(300):
        try: it,a,b,r,k=fstep(it,a,b)
        except Exception as e:
            key=str(e)[:30]; NI[key]+=1; ex.setdefault(key,(st0,s,fmtI(it[:12],a,b))); break
        if len(it)>60: break
print(runs,NI)
for k,v in ex.items(): print(k,v)
