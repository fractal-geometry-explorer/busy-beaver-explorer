exec(open('/home/user/work/inv/tmev.py').read())
def tape(ws,d0,rpre,W):
    L=[1,0]+rlg(*d0)
    for d in reversed(ws): L+=rlg(*d)
    L+=[1,1,1,0,0]+[1]*W
    return L, list(rpre)+TX+[0]*100
def snap(L,R,q,nl=80,nr=60): return ''.join(map(str,reversed(L[:nl])))+'<'+q+'>'+''.join(map(str,R[:nr]))
def run(L,R,q='C',maxs=10**6,every=None,stopf=None):
    L=list(L); R=list(R); mind=0; pos=0
    for s in range(maxs):
        if stopf and stopf(L,R,q,s): return L,R,q,s
        x=tm[(q,R[0])]
        if x is None: print('HALT',s); return L,R,q,s
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0)); R.append(0) if len(R)<200 else None; pos+=1
        else: R.insert(0,L.pop(0) if L else 0); pos-=1
        q=n
    return L,R,q,s
