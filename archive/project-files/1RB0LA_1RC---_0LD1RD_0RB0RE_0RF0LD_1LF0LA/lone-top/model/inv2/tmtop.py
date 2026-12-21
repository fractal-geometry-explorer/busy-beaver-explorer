exec(open('/home/user/work/inv/tmev.py').read())
N_={(3,2):'m',(2,2):'0',(3,3):'1',(2,3):'2',(3,4):'3'}
def topenc(tp):
    if tp=='TL': return [1,1,1,0,0]
    return rlg(*{'TD1':(3,3),'TD2':(2,3),'TD3':(3,4)}[tp])+[0]
def parse_top(L):
    """L nearest-first starting after [1,0]; returns (digits nearest-first, top) or None"""
    i=0; ds=[]
    while i<len(L):
        if L[i:i+5]==[1,1,1,0,0] and L[i+5:i+6]==[1]: return ds,'TL'
        found=None
        for n in range(1,10):
            for f in range(1,10):
                c=rlg(n,f)
                if L[i:i+len(c)]==c and (found is None or len(c)>len(found[1])): found=((n,f),c)
        if not found: return None
        j=i+len(found[1])
        if L[j:j+2]==[0,1] and found[0] in ((3,3),(2,3),(3,4)):
            # could be TDig top; prefer top if after it the wall starts
            rest=L[j+1:j+40]
            if all(v==1 for v in rest[:20]):
                return ds,{(3,3):'TD1',(2,3):'TD2',(3,4):'TD3'}[found[0]]
        ds.append(found[0]); i=j
    return None
def tm_event_top(ws,d0,tp,rpre,marker,W=400,maxs=2000000):
    L=[1,0]+rlg(*d0)
    for d in reversed(ws): L+=rlg(*d)
    L+=topenc(tp)+[1]*W
    R=list(rpre)+TX+[0]*100; q='C'; want=([1]*6 if marker else [])+TX
    for s in range(maxs):
        if q=='C' and R[:len(want)]==want and all(v==0 for v in R[len(want):]) and L[:2]==[1,0]:
            p=parse_top(L[2:])
            if p and len(p[0])>=1:
                ds,t=p
                return ('done', list(reversed(ds[1:])), ds[0], t)
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0)); R.append(0)
        else:
            if not L: return ('escL',)
            R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
def shw(r):
    if r[0]!='done': return str(r)
    return r[3]+':'+''.join(N_.get(x,'<%d%d>'%x) for x in r[1])+'|'+N_.get(r[2],'<%d%d>'%r[2])
