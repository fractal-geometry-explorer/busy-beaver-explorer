# n-gram closed-position-set search on DeepMind's stack system for 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA.
# Abstract config: (mode, left window, right window), windows = first k-1 items (head first), '$' = end of list.
# Items (a, m) with a capped at A (A means >= A) and m capped at MM.
import sys
from gstep import START
k=int(sys.argv[1]); A=int(sys.argv[2]); MM=int(sys.argv[3])
E='$'
def cap(a,m): return (min(a,A),min(m,MM))
NL=set(); NR=set()
def window_of(lst):
    w=[cap(*x) for x in lst]+[E]*k
    grams=set(tuple(w[i:i+k]) for i in range(len(lst)+1))
    return tuple(w[:k-1]),grams
def pop(w,N):
    """yield (item, new window); item E means empty list (window unchanged)."""
    if w[0]==E: yield (E,w); return
    for g in N:
        if g[:k-1]==w: yield (w[0], w[1:]+(g[k-1],))
def push(w,x,N,new):
    g=(x,)+w
    if g not in N: new.add(g)
    return g[:k-1]
def vals_a(a):   # concrete values an abstract a may stand for (for subtraction)
    return [a] if a<A else [A,A+1,A+2]
def vals_m(m):
    return [m] if m<MM else [MM,MM+1,MM+2,MM+3]
class Ctx:
    def __init__(s): s.newL=set(); s.newR=set()
def succ(cfg,c):
    mode,wL,wR=cfg
    out=[]
    def pushL(w,x): return push(w,cap(*x),NL,c.newL)
    def pushR(w,x): return push(w,cap(*x),NR,c.newR)
    def ones_D(n_list,wL,wR):
        # n_list: set of possible n (ints, the large ones represent >= : add extra pushes)
        res=[]
        for n in n_list:
            w=wR
            for _ in range(n//2): w=pushR(w,(0,0))
            if n%2==0: res.append(('MD',wL,w))
            else:
                for x,wl in pop(wL,NL):
                    if x==E: res.append(('MA',pushL(wL,(0,0)),w)); continue
                    a,m=x
                    if a==0:
                        for mv in vals_m(m): res.append(('MA',pushL(wl,(0,mv+1)),w))
                    else:
                        for av in vals_a(a): res.append(('MA',pushL(pushL(wl,(av-1,m)),(0,0)),w))
        return res
    def big(n):  # n possibly representing >= n : add more to saturate window
        return [n] if n< 2*MM+2 else list(range(n,n+2*k+2))
    def p01(wl):  # returns list of new windows
        res=[]
        for x,w in pop(wl,NL):
            if x==E: res.append(pushL(wl,(0,0))); continue
            a,m=x
            for av in vals_a(a):
                if av<=1:
                    for mv in vals_m(m): res.append(pushL(w,(0,mv+1)))
                else: res.append(pushL(pushL(w,(av-2,m)),(0,0)))
        return res
    def pa1(s,wl):
        res=[]
        for x,w in pop(wl,NL):
            if x==E: res.append(pushL(wl,(s,1))); continue
            a,m=x
            if a==0: res.append(pushL(pushL(w,(0,m)),(s,1)))
            else:
                for av in vals_a(a): res.append(pushL(pushL(w,(av-1,m)),(s,1)))
        return res
    def right_dispatch(wL,newmode_fn):
        pass
    if mode in ('MA','MF'):
        for y,wr in pop(wR,NR):
            if y==E: out.append(('MD',wL,pushR(wR,(0,0)))); continue
            d,w=y
            if d==0:
                if w==0: out.append(('MF',pushL(wL,(0,0)),wr))
                elif w==1: out.append(('MA',pushL(wL,(1,0)),wr))
                else: return None
            elif d==1:
                for wv in vals_m(w): out.append(('MD',wL,pushR(wr,(0,wv+1))))
            else:
                for dv in vals_a(d): out.append(('MD',wL,pushR(pushR(wr,(dv-2,w)),(0,0))))
        return out
    # MD
    for x1,wl1 in pop(wL,NL):
        if x1==(0,0):
            for x2,wl2 in pop(wl1,NL):
                if x2==E: out+=ones_D([1],wl1,pushR(wR,(0,0)))
                elif x2[0]==0: out+=ones_D(big(x2[1]+2),wl2,pushR(wR,(0,0)))
                else:
                    for av in vals_a(x2[0]): out+=ones_D([1],pushL(wl2,(av-1,x2[1])),pushR(wR,(0,0)))
        elif x1!=E and x1[0]==0:
            # bump3 on GR head
            ws=[]
            for y,wr in pop(wR,NR):
                if y==E: ws.append(wR)
                else: ws.append(pushR(wr,(y[0]+3,y[1])))
            for wr2 in ws:
                for mv in vals_m(x1[1]): out+=ones_D(big(mv-1),wl1,wr2)
        else:
            for y,wr in pop(wR,NR):
                if y==E:
                    for w in p01(wL): out.append(('MA',w,pushR(wR,(0,0))))
                    continue
                d,ww=y
                if d==0:
                    if ww==0:
                        for w in pa1(0,wL): out.append(('MF',w,wr))
                    elif ww==1:
                        for w in pa1(1,wL): out.append(('MA',w,wr))
                    else: return None
                elif d==1:
                    for wv in vals_m(ww):
                        for w in p01(wL): out.append(('MA',w,pushR(wr,(0,wv+1))))
                else:
                    for dv in vals_a(d):
                        for w in p01(wL): out.append(('MA',w,pushR(pushR(wr,(dv-2,ww)),(0,0))))
    return out
mode,gL,GR=START
wL,gl=window_of(gL); wR,gr=window_of(GR); NL|=gl; NR|=gr
seen={(mode,wL,wR)}; todo=[(mode,wL,wR)]
it=0
while True:
    while todo:
        cfg=todo.pop(); c=Ctx()
        s=succ(cfg,c)
        if s is None:
            print('FAIL: reaches the halting doorway from',cfg, 'configs',len(seen),'grams',len(NL),len(NR)); sys.exit(1)
        if c.newL or c.newR:
            NL|=c.newL; NR|=c.newR
            todo=list(seen)  # recheck everything
        for t in s:
            if t not in seen: seen.add(t); todo.append(t)
        it+=1
        if len(seen)>2_000_000: print('too big'); sys.exit(2)
    break
print('CLOSED: configs',len(seen),'left grams',len(NL),'right grams',len(NR))
