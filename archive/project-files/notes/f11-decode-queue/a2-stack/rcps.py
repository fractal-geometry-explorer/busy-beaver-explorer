# Closed-set search on DeepMind's stack system with runs of (0,0) compressed to one token B(c),
# c in {1,2,3,'e' (even >=4), 'o' (odd >=5)}. Windows of k-1 tokens per side, shared k-gram sets per side.
import sys
from gstep import START
k=int(sys.argv[1]); A=int(sys.argv[2]); MM=int(sys.argv[3]); LIM=int(sys.argv[4]) if len(sys.argv)>4 else 3_000_000
E='$'; Z=(0,0)
NL=set(); NR=set(); NEW=[set(),set()]
def capi(x): return (min(x[0],A),min(x[1],MM))
def inc(c): return {1:2,2:3,3:'e','e':'o','o':'e'}[c]
def dec(c): return {1:[None],2:[1],3:[2],'e':[3,'o'],'o':['e']}[c]
def tokens(lst):
    out=[]
    for x in lst:
        if x==Z:
            if out and out[-1][0]=='B': out[-1]=('B',inc(out[-1][1]))
            else: out.append(('B',1))
        else: out.append(capi(x))
    return out
def window_of(lst,N):
    t=tokens(lst)+[E]*k
    for i in range(len(t)-k+1):
        N.add(tuple(t[i:i+k]))
        if t[i]==E: break
    return tuple(t[:k-1])
def ptok(w,N):  # pop a token: yields (token, new window)
    if w[0]==E: yield (E,w); return
    for g in N:
        if g[:k-1]==w: yield (w[0],w[1:]+(g[k-1],))
def pshtok(w,t,side):
    N=NR if side else NL
    g=(t,)+w
    if g not in N: NEW[side].add(g)
    return g[:k-1]
def pop(w,side):
    """yield (item, new window) for popping one item."""
    N=NR if side else NL
    for t,w2 in ptok(w,N):
        if t==E: yield (E,w); continue
        if t[0]=='B':
            for c in dec(t[1]):
                yield (Z, w2 if c is None else pshtok(w2,('B',c),side))
        else: yield (t,w2)
def push(w,x,side):
    x=capi(x)
    if x==Z:
        if w[0]!=E and w[0][0]=='B':
            N=NR if side else NL
            # replace head token: pop it (window shift is exact: we know the head) -> need the rest: use grams
            res=[]
            for t,w2 in ptok(w,N): res.append(pshtok(w2,('B',inc(t[1])),side))
            return res
        return [pshtok(w,('B',1),side)]
    if w[0]!=E and w[0][0]!='B' and False: pass
    return [pshtok(w,x,side)]
def va(a): return [a] if a<A else [A,A+1,A+2,A+3]
def vm(m): return [m] if m<MM else [MM,MM+1,MM+2,MM+3]
def pushes(ws,x,side):
    out=[]
    for w in ws: out+=push(w,x,side)
    return out
def ones_D(n,wL,wRs):
    res=[]
    for wR in wRs:
        ws=[wR]
        for _ in range(n//2): ws=pushes(ws,Z,1)
        for w in set(ws):
            if n%2==0: res.append(('MD',wL,w))
            else:
                for wl in push01(wL): res.append(('MA',wl,w))
    return res
def push01(wL):
    out=[]
    for x,w in pop(wL,0):
        if x==E: out+=push(wL,Z,0); continue
        a,m=x
        if a==0:
            for mv in vm(m): out+=push(w,(0,mv+1),0)
        else:
            for av in va(a): out+=pushes(push(w,(av-1,m),0),Z,0)
    return out
def p01(wL):
    out=[]
    for x,w in pop(wL,0):
        if x==E: out+=push(wL,Z,0); continue
        a,m=x
        for av in va(a):
            if av<=1:
                for mv in vm(m): out+=push(w,(0,mv+1),0)
            else: out+=pushes(push(w,(av-2,m),0),Z,0)
    return out
def pa1(s,wL):
    out=[]
    for x,w in pop(wL,0):
        if x==E: out+=push(wL,(s,1),0); continue
        a,m=x
        if a==0: out+=pushes(push(w,(0,m),0),(s,1),0)
        else:
            for av in va(a): out+=pushes(push(w,(av-1,m),0),(s,1),0)
    return out
def big(n): return [n] if n<2*MM+2 else list(range(n,n+2*k+6))
def succ(cfg):
    mode,wL,wR=cfg; out=[]
    def rdispatch(wL,turn):
        res=[]
        for y,wr in pop(wR,1):
            if y==E:
                for wl in (p01(wL) if turn else [None]): res.append(('MA' if turn else 'MD', wl if turn else wL, None, push(wR,Z,1)))
                continue
            d,w=y
            if d==0:
                if w==0:
                    for wl in (pa1(0,wL) if turn else push(wL,Z,0)): res.append(('MF',wl,[wr]))
                elif w==1:
                    for wl in (pa1(1,wL) if turn else push(wL,(1,0),0)): res.append(('MA',wl,[wr]))
                else: return None
            elif d==1:
                for wv in vm(w):
                    for wl in (p01(wL) if turn else [wL]): res.append(('MA' if turn else 'MD',wl,push(wr,(0,wv+1),1)))
            else:
                for dv in va(d):
                    for wl in (p01(wL) if turn else [wL]): res.append(('MA' if turn else 'MD',wl,pushes(push(wr,(dv-2,w),1),Z,1)))
        flat=[]
        for r in res:
            if len(r)==4: 
                for w in r[3]: flat.append((r[0],r[1],w))
            else:
                for w in r[2]: flat.append((r[0],r[1],w))
        return flat
    if mode in ('MA','MF'): return rdispatch(wL,False)
    for x1,wl1 in pop(wL,0):
        if x1==Z:
            for x2,wl2 in pop(wl1,0):
                if x2==E: out+=ones_D(1,wl1,push(wR,Z,1))
                elif x2[0]==0: 
                    for mv in vm(x2[1]): out+=ones_D_multi(big(mv+2),wl2,push(wR,Z,1))
                else:
                    for av in va(x2[0]):
                        for wl3 in push(wl2,(av-1,x2[1]),0): out+=ones_D(1,wl3,push(wR,Z,1))
        elif x1!=E and x1[0]==0:
            wrs=[]
            for y,wr in pop(wR,1):
                if y==E: wrs.append(wR)
                else:
                    if y==(0,1) or y[1]>=1: DANGER.append((cfg,y))
                    wrs+=push(wr,(y[0]+3,y[1]),1)
            for mv in vm(x1[1]): out+=ones_D_multi(big(mv-1),wl1,wrs)
        else:
            r=rdispatch(wL,True)
            if r is None: return None
            out+=r
    return out
def ones_D_multi(ns,wL,wRs):
    res=[]
    for n in ns: res+=ones_D(n,wL,wRs)
    return res
DANGER=[]
mode,gL,GR=START
s0=(mode,window_of(gL,NL),window_of(GR,NR))
seen={s0}; todo=[s0]
while todo:
    cfg=todo.pop()
    s=succ(cfg)
    if s is None or DANGER:
        print('FAIL', 'doorway' if s is None else 'danger', cfg, DANGER[:1], 'configs',len(seen),'grams',len(NL),len(NR)); sys.exit(1)
    if NEW[0] or NEW[1]:
        NL|=NEW[0]; NR|=NEW[1]; NEW[0]=set(); NEW[1]=set(); todo=list(seen)
    for t in s:
        if t not in seen: seen.add(t); todo.append(t)
    if len(seen)>LIM: print('LIMIT'); sys.exit(2)
print('CLOSED: configs',len(seen),'grams',len(NL),len(NR))
