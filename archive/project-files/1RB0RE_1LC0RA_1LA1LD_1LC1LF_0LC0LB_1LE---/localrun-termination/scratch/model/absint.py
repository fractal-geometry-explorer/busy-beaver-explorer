"""Abstract interpretation of the block model: values (q, lc, yc) with lc in 1..7 (7 = >=7), yc in 0..3 (3 = >=3)
or '*' (unknown).  Returns, per call, the set of possible outputs ('HALT' or (q, lc, yc))."""
from functools import lru_cache
TOP=7; YT=3
def lc(n): return min(max(n,0),TOP) if isinstance(n,int) else n
def L(lcl, d):
    """possible classes of l+d for l in class lcl"""
    if lcl<TOP: return {lc(lcl+d)}
    return {lc(v) for v in range(TOP+d, TOP+d+TOP+3)}  # l >= TOP
def Yc(v): return min(v,YT)
def YofL(lcl,d):
    if lcl<TOP: return {Yc(lcl+d)}
    return {Yc(v) for v in range(TOP+d, TOP+d+6)}
def ys(yc): return [0,1,2,3] if yc=='*' else [yc]
TABLE={}
def get(key): return want(key)
def step(q,t,l,yc):
    """one abstract evaluation using current TABLE for recursive calls. l is a class 1..7 (or 0 for B,2,0)."""
    out=set()
    if q=='F' or (q=='D' and t==2): return {'HALT'}
    if q=='C':
        for l2 in L(l,2 if t==1 else 3): out.add(('C' if t==1 else 'E', l2, yc))
        return out
    if q=='D':
        for l2 in L(l,2): out.add(('E',l2,yc))
        return out
    if q=='E' and t==1:
        for y in YofL(l,-1): out.add(('C',2,y))
        return out
    if q=='E' and t==2 and l>=7: return {('D',3,1)}
    if q=='A' and t==1 and l>=2:
        for y in YofL(l,-2): out.add(('A',3,y))
        return out
    if q=='A' and t==2:
        if l==1: return {('A',3,0)}
        for y in YofL(l,-2): out.add(('C',4,y))
        return out
    if q=='B' and t==1 and l>=6: return {('D',3,1)}
    if q=='B' and t==2 and l>=3: return {('A',3,1)}
    if q=='B' and t==2 and l==0:
        for y in ys(yc):
            for l2 in ([4+y] if y<YT else range(4+YT,4+YT+4)): out.add(('C',lc(l2),'*'))
        return out
    if q=='B' and ((t==2 and l in (1,2)) or (t==1 and l==2)):
        tt = l if t==2 else 1
        for y in ys(yc):
            ycl = 0 if y==0 else y   # inner B,2 with l = Y0 (class)
            inner = get(('B',2,min(y,TOP) if y<YT else 3,'*')) if y>0 else get(('B',2,0,'*'))
            if y>=YT:  # Y0 >= 3: inner B,2,Y0 with Y0>=3 -> local
                inner = {('A',3,1)}
            for r in inner: out |= chainA(r,tt)
        return out
    if q=='A' and t==1 and l==1:
        for y in ys(yc):
            if y==0: out.add(('?','A11y0')); continue
            inner = get(('B',2,y,'*')) if y<YT else {('A',3,1)}
            for r in inner: out |= glueA(r)
        return out
    if q=='E' and t==2 and l==5:
        # A,1,1 on [1,1]+Y = glueA(B,2,1 on [1]+Y) = glueA(chain1(B,2,1 on Y))
        for r in get(('B',2,1,'*')):
            for r2 in chainA(r,1):
                for r3 in glueA(r2): out |= glueCD(r3)
        return out
    out.add(('?',q,t,l)); return out
def chainA(r,t):
    if r=='HALT' or r[0]=='?': return {r}
    q,l,y=r
    return get((q,t,l,y)) if (q,t,l,y) in TABLE else want((q,t,l,y))
def glueCD(r):
    if r=='HALT' or r[0]=='?': return {r}
    q,l,y=r; out=set()
    if q=='C':
        for l2 in L(l,1): out.add(('D',l2,y))
    elif q=='D':
        for l2 in L(l,1): out.add(('F',l2,y))
    else: out.add(('?','glueCD',q))
    return out
def glueA(r):
    if r=='HALT' or r[0]=='?': return {r}
    q,l,y=r; out=set()
    if q=='C':
        for l2 in L(l,1): out.add(('D',l2,y))
    elif q=='D':
        for l2 in L(l,1): out.add(('F',l2,y))
    elif q=='E':
        for y2 in YofL(l,-1): out.add(('B',1,y2))
    elif q=='A':
        if l>=2:
            for y2 in YofL(l,-2): out.add(('C',2,y2))
        else: out.add(('A',2,y))
    elif q=='F': out.add('HALT')
    else: out.add(('?','glueA',q))
    return out
PENDING=set()
def want(key):
    if key not in TABLE: TABLE[key]=set(); PENDING.add(key)
    return TABLE[key]
def solve(roots):
    for r in roots: want(r)
    changed=True; it=0
    while changed:
        changed=False; it+=1
        PENDING.clear()
        for key in list(TABLE):
            new=step(*key)
            if not new <= TABLE[key]:
                TABLE[key] |= new; changed=True
        if PENDING: changed=True
    return it
if __name__=='__main__':
    # B,2 inner calls with any tail: register keys
    for l in range(0,3): want(('B',2,l,'*'))
    pass
    it=solve([('B',2,2,'*')])
    print('iterations',it,'keys',len(TABLE))
    print('B,2,2,* ->',sorted(map(str,TABLE[('B',2,2,'*')])))
    bad=[(k,v) for k,v in TABLE.items() if any(isinstance(x,tuple) and x[0]=='?' for x in v)]
    print('unhandled',len(bad)); 
    for k,v in bad[:8]: print('  ',k,[x for x in v if isinstance(x,tuple) and x[0]=='?'])
