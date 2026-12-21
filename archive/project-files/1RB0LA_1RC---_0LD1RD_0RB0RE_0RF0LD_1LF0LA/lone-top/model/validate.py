import sys, random
MAXTM=300000
exec(open('model.py').read())
rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
ALPH=[(3,2),(2,2),(3,3),(2,3),(2,3),(3,4),(4,2),(4,3),(4,4),(5,2),(5,3),(5,4),(2,4)]
RPRE={'inc':[0,0],'abs':[1]*6,'odd':[0,1,1,1,1,1,1,0,0,0,0]}
TX=[0,0,0,0,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def tm_event(ws,d0,rpre,marker):
    L=[1,0]+rlg(*d0)
    for d in reversed(ws): L+=rlg(*d)
    L+=[1,1,1,0,0]+[1]*12
    R=list(rpre)+TX+[0]*100; q='C'; want=([1]*6 if marker else [])+TX
    for s in range(MAXTM):
        if q=='C' and R[:len(want)]==want and all(v==0 for v in R[len(want):]) and L[:2]==[1,0]:
            # parse generalised digits down to base
            i=2; ds=[]
            while L[i:i+5]!=[1,1,1,0,0] or (L[i+5:i+6]!=[1]):
                found=None
                for n in range(1,10):
                    for f in range(1,10):
                        c=rlg(n,f)
                        if L[i:i+len(c)]==c: found=((n,f),c); break
                    if found: break
                if not found: ds=None; break
                ds.append(found[0]); i+=len(found[1])
            if ds is not None and len(ds)>=1:
                return ('done', list(reversed(ds[1:])), ds[0])
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0)); R.append(0)
        else:
            if not L: return ('escL',)
            R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
from collections import Counter
C=Counter()
for t in range(N):
    k=rng.randint(1,7)
    ws=[rng.choice(ALPH[:6]) for _ in range(k)]
    for j in range(rng.choice([0,0,1,2])): ws[rng.randrange(k)]=rng.choice(ALPH)
    d0=rng.choice([(2,2),(3,3),(2,3),(3,4),(3,2)])
    ev=rng.choice(list(RPRE)); marker= ev=='odd'
    try: m=event(ws,d0,RPRE[ev],marker); mres=('done',m[1],m[2])
    except Flag as e: m=None; mres=('FLAG',str(e.args[0])[:80])
    t_=tm_event(ws,d0,RPRE[ev],marker)
    ok = (mres==t_) if m else None
    key=(ev, 'flag' if m is None else ('match' if ok else 'MISMATCH'), t_[0])
    C[key]+=1
    if m is not None and not ok: print('MISMATCH',ev,ws,d0,'model',mres,'tm',t_)
    if m is None and t_[0]=='done' and C[key]<=3: print('flag',ev,ws,d0,mres,'tm',t_)
for k,v in sorted(C.items()): print(k,v)
