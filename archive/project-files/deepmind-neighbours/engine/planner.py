"""Greedy planner over DeepMind's engine: from a config, pick the next command by itself.
Order: counter (.b with maximal calls), scan with maximal n, macro, single machine step."""
import sys
sys.setrecursionlimit(100000)
from engine import *
# qi = mirror of DeepMind's table 1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA
QI={(0,0):(1,1,'L'),(0,1):(4,1,'L'),(1,0):(2,1,'R'),(1,1):(1,1,'L'),(2,0):(0,1,'L'),(2,1):(3,0,'R'),
    (3,0):(2,1,'L'),(3,1):(1,0,'R'),(4,0):(5,0,'L'),(5,0):(3,0,'R'),(5,1):(0,1,'L')}
def step1(c,T=QI):
    l,r,q,d=qk('R',c)
    b,r2=pop(r)
    if (q,b) not in T: return 'HALT'
    q2,w,mv=T[(q,b)]
    if mv=='R': return (push((w,),1,l),r2,q2,'R')
    return (l,push((w,),1,r2),q2,'L')
def maxn(f,cap=10**100000):
    """largest n>=1 with f(n) not None (f monotone); returns (n,result) or (0,None)."""
    r=f(1)
    if r is None: return 0,None
    if callable(cap): cap=cap()
    lo,lor=1,r; hi=2
    while True:
        r=f(hi)
        if r is None: break
        lo,lor=hi,r; hi*=2
        if hi>cap: hi=cap+1; break
    while hi-lo>1:
        mid=(lo+hi)//2; r=f(mid)
        if r is None: hi=mid
        else: lo,lor=mid,r
    return lo,lor
def count_W(r):
    n,r2=maxn(lambda n: remove_exact(W,n,r),cap=lambda: sum(len(w)*m for w,m in r)//9+1)
    return (n,r2) if n>0 else (0,r)
BYLEN=sorted(range(22),key=lambda p:-len(Q0[p]))
def parse_all(r,budget=3000,maxlen=2000):
    """all maximal digit parses (DFS), each a list of (p,n)"""
    out=[]; cnt=[0]
    def dfs(r,xs):
        cnt[0]+=1
        ext=False
        if len(xs)<maxlen and cnt[0]<budget:
            for p in BYLEN:
                r1=remove_one(Q0[p],r)
                if r1 is None: continue
                n,r2=count_W(r1)
                opts=[(n,r2)]
                if n>0:
                    r3=remove_exact(W,n-1,r1)
                    if r3 is not None: opts.append((n-1,r3))
                for nn,rr in opts:
                    ext=True; dfs(rr,xs+[(p,nn)])
        if not ext and xs: out.append(xs)
    dfs(r,[])
    return out
def parse_digits(r,limit=200):
    ps=parse_all(r)
    return (max(ps,key=len) if ps else []),None
def calls(xs):
    ts=[]; cur=list(xs)
    while len(ts)<400:
        def f(t):
            z=qZ_open(t,cur)
            return z if (z is not None and z[2]==0) else None
        t,z=maxn(f,cap=10**(5+max(len(str(n)) for p,n in cur)))
        if t==0: break
        ts.append(t); cur=z[1]
    return ts
def counter_cmd(c):
    if c[2]!=3: return None
    zl,zr,_,_=qk('R',c)
    l0=remove_one(UREV,zl)
    if l0 is None or not zeros(l0): return None
    k,r0=count_W(zr)
    best=None
    ps=sorted(parse_all(r0),key=lambda xs:-sum(len(Q0[p])+9*n for p,n in xs))[:6]
    for xs in ps:
        ts=calls(xs)
        if ts and (best is None or sum(ts)>sum(best[0])): best=(ts,xs)
    if best is None: return None
    ts,xs=best
    return ('app','b',[k,[[(ts,xs)]]])
class Planner:
    def __init__(s,macros,scans,T=QI):
        s.E=Engine(macros,scans); s.T=T
        s.stats={'b':0,'s':0,'m':0,'step':0}; s.use_macros=False; s.edge=40; s.minscan=3
    def next(s,c):
        cmd=counter_cmd(c)
        if cmd is not None:
            c2=s.E.exec_cmd(cmd,c)
            if c2 is not None: s.stats['b']+=1; return cmd,c2
        if nonblank_len(c[0])>=s.edge:
          for i,sc in s.E.S.items():
            if sc[0]!=c[2]: continue
            n,c2=maxn(lambda n: use_scan(sc,n,c),cap=lambda: sum(len(w)*m for w,m in c[0]+c[1])//max(1,len(sc[2]))+1)
            if n>=s.minscan:
                n-=1; c2=use_scan(sc,n,c)
                s.stats['s']+=1; return ('app','s',[i,n]),c2
        for i,m in (s.E.M.items() if s.use_macros else ()):
            c2=apply_macro(m,c)
            if c2 is not None: s.stats['m']+=1; return ('app','m',[i]),c2
        s.stats['step']+=1
        return ('step',),step1(c,s.T)
def size(c): return sum(len(w) for w,_ in c[0])+sum(len(w) for w,_ in c[1])
def tape_len(c): return sum(len(w)*n for w,n in c[0])+sum(len(w)*n for w,n in c[1])

def nonblank_len(runs):
    """length of the part of a run list before an all-zero tail (capped)"""
    tot=0; last=0
    for w,n in runs:
        tot+=len(w)*n
        if any(w): last=tot
        if last>10**6: break
    return last
_WORDS=None
def set_words(words):
    global _WORDS
    ws=set(tuple(w) for w in words if len(w)>=2)
    ws|={W,(0,0,1,0,1,0,1,0,1),(0,1),(1,0)}
    _WORDS=sorted(ws,key=len,reverse=True)
def _encode(bits,out):
    i=0; n=len(bits)
    while i<n:
        best=None
        for w in _WORDS:
            L=len(w); m=0
            while i+(m+1)*L<=n and tuple(bits[i+m*L:i+(m+1)*L])==w: m+=1
            if m>=2 and (best is None or m*L>best[1]*len(best[0])): best=(w,m)
        if best: out.append(best); i+=best[1]*len(best[0])
        else:
            if out and out[-1][0]==(bits[i],): out[-1]=(out[-1][0],out[-1][1]+1)
            else: out.append(((bits[i],),1))
            i+=1
def compress(runs,small=64):
    out=[]; buf=[]
    for w,n in runs:
        if len(w)*n<=small: buf.extend(list(w)*n)
        else:
            if buf: _encode(buf,out); buf=[]
            out.append((w,n))
    if buf: _encode(buf,out)
    # merge equal neighbours
    res=[]
    for w,n in out:
        if res and res[-1][0]==w: res[-1]=(w,res[-1][1]+n)
        else: res.append((w,n))
    return res
