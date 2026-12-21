# symbolic event map for wall phases (hypothesis), validated against the C oracle
from canon import canon
def borrow(rest):
    # remove one unit from the level below a zero level; returns list to append (first entry merged into previous n)
    if not rest: return None
    n1,m1=rest[0]
    if m1>0: return [(n1,m1-1)]+rest[1:]
    return ('merge',n1-1,rest[1:])
def zl(base,rest):
    b=borrow(rest)
    if b is None: return [(base-1,3)]
    if isinstance(b,tuple): return [(base+b[1],3)]+b[2]
    return [(base,3)]+b
def flip(s):
    """s = stack starting with chain (2,c1)...(2,ck) then X ...; returns (newstack_prefix_and_rest, entries)"""
    k=0
    while k<len(s) and s[k][0]==2: k+=1
    ch=[s[i][1] for i in range(k)]
    E=[c+1 for c in ch]; E[0]-=1          # nearest raw
    rest=s[k:]
    if ch[-1]==0 and k>=2 and (not rest or rest[0][0]==0):
        if not rest: lvl=[(7,1)]
        else:
            m0=rest[0][1]; b=borrow(rest[1:])
            if b is None: lvl=[(2*m0+7,1)]
            elif isinstance(b,tuple): lvl=[(2*m0+8+b[1],1)]+b[2]
            else: lvl=[(2*m0+8,1)]+b
        return ('SPECIAL',lvl,E[:-1][::-1])
    if rest and rest[0][0]>=3:
        n,m=rest[0]; ns=[(n-3,m+4)]+rest[1:]; d=0
    elif rest and rest[0][0]==0:
        n,m=rest[0]
        ns=zl(2*m+5,rest[1:])
        d=-2
    elif not rest:
        ns=[(4,3)]; d=-2
    else: return None
    E=E[::-1]; E[0]+=d
    return ns,E
def ev(s,r):
    o=ev0(s,r)
    if o is None or isinstance(o,str): return o
    q=list(o[1])
    while q and q[-1]==0: q.pop()
    return o[0],q
def scan(first_levels, top, s_rest, r, j, off, Q=None, zero_below=False):
    # Q: value of 2x+off for the element at r[j] if it is virtual (zero top); then r[j] is the element AFTER it
    L=list(first_levels)
    def fin(levels, q):
        # levels: new levels nearest-first, to be placed above top/s_rest
        if zero_below:
            # deepest new level borrows from s_rest (top already consumed)
            *upper, deep = levels
            n_d, m_d = deep
            b=borrow(s_rest)
            if b is None: return canon(upper+[(n_d-1,m_d)]), q
            if isinstance(b,tuple): return canon(upper+[(n_d+b[1],m_d)]+b[2]), q
            return canon(upper+[deep]+b), q
        return canon(levels+([top] if top is not None else [])+s_rest), q
    first=True
    while True:
        if Q is not None and first:
            q2=Q; jx=j-1
        else:
            if j>=len(r):
                nn,mm=L[0]; L[0]=(nn,mm+1)
                return fin([(0,0)]+L,[]) if not zero_below else fin([(0,0)]+L,[])
            q2=2*r[j]+off; jx=j
        first=False
        nxt=jx+1
        if nxt<len(r) and r[nxt]==1:
            L.insert(0,(q2+1,1)); off=0; j=nxt+1; continue
        if nxt>=len(r):
            return fin([(0,0),(q2+1,0)]+L,[])
        y=r[nxt]
        if y==0:
            if nxt+1<len(r): return fin([(0,r[nxt+1]),(q2+1,0)]+L, r[nxt+2:])
            return fin([(0,0),(q2+1,0)]+L,[])
        if y<2: return None
        return fin([(q2-2,3)]+L,[y-2]+r[nxt+1:])
def ev0(s,r):
    if not r:
        if s[0]==(0,0) and len(s)>1 and s[1][0]==2:
            f=flip(s[1:])
            if f is None: return None
            if f[0]=='SPECIAL':
                _,lvl,E=f
                if not E: return None
                return scan([lvl[0]],None,lvl[1:],E,0,0)
            ns,E=f
            if E and E[0]<0: return None
            return canon(ns),E
        return None
    s=list(s); r=list(r)
    a=r[0]; b=r[1] if len(r)>1 else None; c=r[2] if len(r)>2 else None
    n,m=s[0]
    if not r: return None
    if a>=4 or (a==3 and b in (0,1)):
        return scan([],(n,m+3),s[1:],r,0,-6)
    if a==2:
        return scan([(2,0)],(n,m+1),s[1:],r,1,0)
    if a>=4:
        if b is None: return canon([(0,0),(2*a-5,0),(n,m+3)]+s[1:]),[]
        if b>=2: return canon([(2*a-8,3),(n,m+3)]+s[1:]),[b-2]+r[2:]
        if b==1:
            if c is None: return canon([(0,0),(2*a-5,2),(n,m+3)]+s[1:]),[]
            d=r[3] if len(r)>3 else None
            if d is None: return canon([(0,0),(2*c+1,0),(2*a-5,1),(n,m+3)]+s[1:]),[]
            if d>=2: return canon([(2*c-2,3),(2*a-5,1),(n,m+3)]+s[1:]),[d-2]+r[4:]
        return None
    if a==1:
        if b is None: return canon([(n,m+2)]+s[1:]),[]
        return canon([(n,m+b+2)]+s[1:]),r[2:]
    if a==2:
        if b is None: return canon([(0,0),(2,1),(n,m+1)]+s[1:]),[]
        if c is None: return canon([(0,0),(2*b+1,0),(2,0),(n,m+1)]+s[1:]),[]
        if c>=2: return canon([(2*b-2,3),(2,0),(n,m+1)]+s[1:]),[c-2]+r[3:]
        return None
    if a==3 and b is None: return canon([(0,0),(n,m+4)]+s[1:]),[]
    if a==3 and b==1 and n!=2:
        if c is None: return canon([(0,0),(n,m+6)]+s[1:]),[]
        d=r[3] if len(r)>3 else None
        if d is None: return canon([(0,0),(2*c+1,0),(n,m+5)]+s[1:]),[]
        if d>=2: return canon([(2*c-2,3),(n,m+5)]+s[1:]),[d-2]+r[4:]
        return None
    if a in (0,3):
        if n==2:
            f=flip(s)
            if f is None: return None
            if f[0]=='SPECIAL':
                _,lvl,E=f
                if b is None: return None
                if a==3: E[-1]+=4; tailq=E+[b-2]+r[2:]
                else: tailq=E+[b-1]+r[2:]
                return scan([lvl[0]],None,lvl[1:],tailq,0,0)
            ns,E=f
            if b is None: return None
            if a==3:
                E[-1]+=4
                if b<2: return None
                return canon(ns),E+[b-2]+r[2:]
            else:
                if b<1: return None
                return canon(ns),E+[b-1]+r[2:]
        if n>=3:
            if b is None:
                return (canon([(0,0),(n,m+4)]+s[1:]),[]) if a==3 else None
            h=2 if a==3 else 1
            if b<h: return None
            return canon([(n-3,m+(7 if a==3 else 3))]+s[1:]),[b-h]+r[2:]
        if n==0:
            if b is None: return None
            Q=2*m+(13 if a==3 else 5); y=b-(2 if a==3 else 1)
            if y>=0:
                rr=[None,y]+r[2:]
                return scan([],None,s[1:],rr,1,0,Q=Q,zero_below=True)
            h=4 if a==3 else 3
            if b<h: return None
            return canon(zl(2*m+(11 if a==3 else 3),s[1:])),[b-h]+r[2:]
    return None
if __name__=='__main__':
    import pickle, sys
    from collections import Counter
    E=pickle.load(open(sys.argv[1],'rb'))
    ok=0; mis=Counter(); un=Counter(); ex={}
    def key(s,r): return (min(r[0],5), min(r[1],3) if len(r)>1 else 'E', min(r[2],3) if len(r)>2 else 'E', min(s[0][0],3), min(s[0][1],4))
    for (s,r),o in E:
        p=ev(s,r)
        if p is None: un[key(s,r)]+=1; ex.setdefault(('u',key(s,r)),((s,r),o)); continue
        if (list(p[0]),list(p[1]))==(list(o[0]),list(o[1])): ok+=1
        else: mis[key(s,r)]+=1; ex.setdefault(('m',key(s,r)),((s,r),o,p))
    print('ok',ok,'mismatch',sum(mis.values()),'unknown',sum(un.values()))
    for k,v in mis.most_common(15): print('MIS',v,k,ex[('m',k)])
    for k,v in un.most_common(25): print('UNK',v,k,ex[('u',k)])
