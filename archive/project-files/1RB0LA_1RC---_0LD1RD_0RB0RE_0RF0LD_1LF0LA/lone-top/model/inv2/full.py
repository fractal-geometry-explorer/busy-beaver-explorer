# full-state events: (top, trail, ws, d0); model fast path for TL, TM fallback otherwise
exec(open('/home/user/work/inv/tmtop.py').read())
EXT=(1,1,0,1,1,0,1,1,1)
WALL=300
def enc(top,trail,ws,d0):
    L=[1,0]+rlg(*d0)
    for d in reversed(ws): L+=rlg(*d)
    if top=='TL': L+=[1,1,1,0,0]
    else: L+=rlg(*top[1])+[0]
    return L+list(trail)+[1]*WALL
def parse_full(L):
    if L[:2]!=[1,0]: return None
    i=2; ds=[]
    while True:
        if L[i:i+5]==[1,1,1,0,0]:
            j=i+5; top='TL'; break
        found=None
        for n in range(1,10):
            for f in range(1,10):
                c=rlg(n,f)
                if L[i:i+len(c)]==c and (found is None or len(c)>len(found[1])): found=((n,f),c)
        if not found: return None
        j=i+len(found[1])
        if L[j:j+1]==[0]:
            top=('TD',found[0]); j+=1; break
        ds.append(found[0]); i=j
    # trail up to the wall (a run of >= 30 ones)
    k=j
    while k<len(L) and not all(v==1 for v in L[k:k+30]): k+=1
    if k>=len(L) or len(ds)<1: return None
    trail=tuple(L[j:k])
    return top,trail,list(reversed(ds[1:])),ds[0]
def tm_full(top,trail,ws,d0,rpre,marker,maxs=3000000):
    L=enc(top,trail,ws,d0)
    R=list(rpre)+TX+[0]*100; q='C'; want=([1]*6 if marker else [])+TX
    for s in range(maxs):
        if q=='C' and L[:2]==[1,0] and R[:len(want)]==want and all(v==0 for v in R[len(want):]):
            p=parse_full(L)
            if p: return ('done',)+p
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0)); R.append(0)
        else:
            if len(L)<WALL//2: return ('wall-eaten',)
            R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
def fs(r):
    if r[0]!='done': return str(r)
    top,trail,ws,d0=r[1:]
    t='TL' if top=='TL' else 'T'+N_.get(top[1],'<%d%d>'%top[1])
    tr=''.join(map(str,trail)).replace('110110111','E')
    return t+'['+tr+']'+''.join(N_.get(x,'<%d%d>'%x) for x in ws)+'|'+N_.get(d0,'<%d%d>'%d0)
