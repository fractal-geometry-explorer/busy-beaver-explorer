"""CTL check with outward-reading NFAs (Lean TM.CTL convention).
Auto: dict(edges=[(q,x,q2)], acc=[...]). Abstract config (s, ql, qr). Least closed set from (A, accL, accR)."""
import collections
def parse(m):
    T={}
    for qi,part in enumerate(m.split('_')):
        for b in (0,1):
            tr=part[3*b:3*b+3]
            T[(qi,b)]=None if tr[0] in '-H' else (int(tr[0]),tr[1],'ABCDEF'.index(tr[2]))
    return T
def pops(M,q):
    out=[(x,q2) for (a,x,q2) in M['edges'] if a==q]
    if q in M['acc']: out.append((0,q))
    return out
def check(m,ML,MR,q0=0,limit=10**7):
    T=parse(m)
    into=collections.defaultdict(list)   # (x, q2) -> [p] with edge p -x-> q2
    for (a,x,b) in ML['edges']: into[('L',x,b)].append(a)
    for (a,x,b) in MR['edges']: into[('R',x,b)].append(a)
    start=[(q0,a,b) for a in ML['acc'] for b in MR['acc']]
    par={s:None for s in start}; todo=collections.deque(start)
    while todo:
        cfg=todo.popleft(); s,ql,qr=cfg
        for (x,qr2) in pops(MR,qr):
            tr=T[(s,x)]
            if tr is None: return ('HALT',cfg,x,trace(par,cfg))
            w,d,s2=tr
            if d=='R': nxt=[(s2,p,qr2) for p in into[('L',w,ql)]]
            else:
                nxt=[]
                for (y,ql2) in pops(ML,ql):
                    for p1 in into[('R',w,qr2)]:
                        for p0 in into[('R',y,p1)]: nxt.append((s2,ql2,p0))
            if not nxt: return ('STUCK',cfg,x,trace(par,cfg))
            for n in nxt:
                if n not in par:
                    par[n]=(cfg,x); todo.append(n)
                    if len(par)>limit: return ('LIMIT',len(par))
    return ('CLOSED',len(par))
def trace(par,c):
    out=[]
    while c is not None:
        p=par[c]; out.append((c,None if p is None else p[1])); c=None if p is None else p[0]
    return out[::-1]
