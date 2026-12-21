# Backward search from the danger event over prefix patterns of the gstep system.
import sys, itertools
from collections import deque
AMAX=int(sys.argv[1]); MMAX=int(sys.argv[2]); MAXLEN=int(sys.argv[3]); LIMIT=int(sys.argv[4])
class Need(Exception):
    def __init__(s,side): s.side=side
class PL:
    """prefix list: known items + closed flag; reading past the known part raises Need."""
    def __init__(s,items,closed,side): s.it=list(items); s.closed=closed; s.side=side
    def empty(s):
        if s.it: return False
        if s.closed: return True
        raise Need(s.side)
    def head(s):
        if s.empty(): return None
        return s.it[0]
    def pop(s):
        x=s.head(); s.it=s.it[1:]; return x
    def push(s,x): s.it=[x]+s.it
def push01(G):
    if G.empty(): G.push((0,0)); return
    a,m=G.pop()
    if a==0: G.push((0,m+1))
    else: G.push((a-1,m)); G.push((0,0))
def p01(G):
    if G.empty(): G.push((0,0)); return
    a,m=G.pop()
    if a<=1: G.push((0,m+1))
    else: G.push((a-2,m)); G.push((0,0))
def pa1(s,G):
    if G.empty(): G.push((s,1)); return
    a,m=G.pop()
    if a==0: G.push((0,m)); G.push((s,1))
    else: G.push((a-1,m)); G.push((s,1))
def bump3(G):
    if G.empty(): return
    a,m=G.pop(); G.push((a+3,m))
def ones_D(n,L,R):
    for _ in range(n//2): R.push((0,0))
    if n%2==0: return 'MD'
    push01(L); return 'MA'
BAD='BAD'
def gAM(L,R):
    if R.empty(): R.push((0,0)); return 'MD'
    d,w=R.pop()
    if d==0:
        if w==0: L.push((0,0)); return 'MF'
        if w==1: L.push((1,0)); return 'MA'
        return BAD
    if d==1: R.push((0,w+1)); return 'MD'
    R.push((d-2,w)); R.push((0,0)); return 'MD'
def gstep(mode,L,R):
    if mode!='MD': return gAM(L,R)
    if not L.empty():
        x1=L.head()
        if x1==(0,0):
            L.pop()
            if L.empty(): R.push((0,0)); return ones_D(1,L,R)
            a2,m2=L.pop()
            if a2==0: R.push((0,0)); return ones_D(m2+2,L,R)
            L.push((a2-1,m2)); R.push((0,0)); return ones_D(1,L,R)
        if x1[0]==0:
            L.pop(); bump3(R); return ones_D(x1[1]-1,L,R)
    # empty or (a+1,m): dispatch on R (L untouched until p01/pa1)
    if R.empty(): p01(L); R.push((0,0)); return 'MA'
    d,w=R.pop()
    if d==0:
        if w==0: pa1(0,L); return 'MF'
        if w==1: pa1(1,L); return 'MA'
        return BAD
    if d==1: p01(L); R.push((0,w+1)); return 'MA'
    p01(L); R.push((d-2,w)); R.push((0,0)); return 'MA'
DROP=[0]
ITEMS=[(a,m) for a in range(AMAX+1) for m in range(MMAX+1)]
def implies(res,pat):
    """res=(mode,Lknown,Lclosed,Rknown,Rclosed) after the step; pat likewise. True if every completion of res matches pat;
    'ext' if more knowledge of the preimage could decide it; False if contradicts."""
    mode,Lk,Lc,Rk,Rc=res; pm,Pl,Plc,Pr,Prc=pat
    if mode!=pm: return False
    out=True
    for k,c,p,pc in ((Lk,Lc,Pl,Plc),(Rk,Rc,Pr,Prc)):
        for i,x in enumerate(p):
            if i<len(k):
                if k[i]!=x: return False
            elif c: return False
            else: out='ext'
        if pc:
            if len(k)>len(p): return False
            if len(k)==len(p) and not c: out='ext'
    return out
def preimages(pat):
    """all minimal prefix patterns (mode, L, Lclosed, R, Rclosed) whose step lands in pat."""
    res=set()
    start=[(m,(),False,(),False) for m in ('MA','MF','MD')]
    q=deque(start)
    while q:
        cand=q.popleft()
        mode,Lq,Lc,Rq,Rc=cand
        L=PL(Lq,Lc,'L'); R=PL(Rq,Rc,'R')
        try:
            nm=gstep(mode,L,R)
        except Need as e:
            side=e.side
            if (len(Lq) if side=="L" else len(Rq))>=MAXLEN: DROP[0]+=1; continue
            exts=[]
            if side=='L':
                exts.append((mode,Lq,True,Rq,Rc))
                exts+=[(mode,Lq+(x,),False,Rq,Rc) for x in ITEMS]
            else:
                exts.append((mode,Lq,Lc,Rq,True))
                exts+=[(mode,Lq,Lc,Rq+(x,),False) for x in ITEMS]
            q.extend(exts); continue
        if nm==BAD: continue
        r=implies((nm,L.it,L.closed,R.it,R.closed),pat)
        if r is True: res.add(cand)
        elif r=='ext':
            # need to know more of the preimage: extend the side that is short
            mode2,Lk,Lc2,Rk,Rc2=(nm,L.it,L.closed,R.it,R.closed)
            pm,Pl,Plc,Pr,Prc=pat
            if (len(Lk)<len(Pl) or (Plc and not Lc2)) and not Lc:
                if len(Lq)>=MAXLEN: DROP[0]+=1; continue
                q.append((mode,Lq,True,Rq,Rc)); q.extend((mode,Lq+(x,),False,Rq,Rc) for x in ITEMS)
            elif not Rc:
                if len(Rq)>=MAXLEN: DROP[0]+=1; continue
                q.append((mode,Lq,Lc,Rq,True)); q.extend((mode,Lq,Lc,Rq+(x,),False) for x in ITEMS)
    return res
def subsumed(p,S):
    """p is implied by some pattern in S (p more specific)."""
    mode,Lq,Lc,Rq,Rc=p
    for i in range(len(Lq)+1):
        for j in range(len(Rq)+1):
            for lc in ([False] + ([Lc] if i==len(Lq) and Lc else [])):
                for rc in ([False] + ([Rc] if j==len(Rq) and Rc else [])):
                    if (mode,Lq[:i],lc,Rq[:j],rc) in S: return True
    return False
danger=[('MD',((0,m),),False,((0,1),),False) for m in range(1,MMAX+1)]
S=set(danger); q=deque(danger)
from gstep import START
while q:
    p=q.popleft()
    for pre in preimages(p):
        if not subsumed(pre,S):
            S.add(pre); q.append(pre)
            if len(S)>LIMIT: print('LIMIT reached',len(S)); q.clear(); break
print('backward set size',len(S),'dropped',DROP[0])
# does the start config (and its forward run) hit S?
def matches(cfg,p):
    mode,gL,GR=cfg; pm,Lq,Lc,Rq,Rc=p
    if mode!=pm: return False
    if list(gL[:len(Lq)])!=list(Lq) or (Lc and len(gL)!=len(Lq)): return False
    if list(GR[:len(Rq)])!=list(Rq) or (Rc and len(GR)!=len(Rq)): return False
    return True
import gstep as G
cfg=START; hit=None
for i in range(200000):
    for p in S:
        if matches(cfg,p): hit=(i,p); break
    if hit: break
    cfg=G.gstep(*cfg)
print('first hit in the real run:',hit)
