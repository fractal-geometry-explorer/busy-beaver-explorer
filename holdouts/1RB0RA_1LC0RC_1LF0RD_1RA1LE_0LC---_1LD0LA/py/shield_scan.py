"""Which other machines shield like this one?  A screen, not a proof.

usage: python3 py/shield_scan.py FROM-TO [SECONDS]      machines FROM to TO of holdouts/BB6_holdouts_515.txt

For every periodic wall w w w ... (w up to 6 cells) that a crossing head can leave behind: in how many forms (state, first
10 cells) can the head come back deep into the wall, if the tape on the other side may be anything?  One form means that a
long block shields what lies behind it, as `shield` in lean/Forever.lean.  Same claims as py/returns.py, cut at 10 cells.
One line per machine: (forms, side of the wall, w, claims, first forms).  SECONDS (default 4) bounds each machine, so
a machine may be missed.  `c/wallwords.cpp` then tells whether the wall occurs in the machine's own run.
"""
import itertools
import multiprocessing as mp
import os
import sys
import time
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from returns import merge  # noqa: E402

KEEP=10
def table(tm,mir):
    T={}
    for s,row in enumerate(tm.split('_')):
        for b in '01':
            t=row[3*int(b):3*int(b)+3]
            if t[2]=='-': T[(s,b)]=None
            else: T[(s,b)]=(t[0],(t[1]=='R')!=mir,ord(t[2])-65)
    return T
class C:
    def __init__(o,T,K,mx): o.T=T;o.K=K;o.claim={};o.users=defaultdict(set);o.work=[];o.mx=mx
    def need(o,k,u):
        if k not in o.claim: o.claim[k]=frozenset(); o.work.append(k)
        if u is not None:o.users[k].add(u)
        return o.claim[k]
    def run(o,s,w,g):
        l=[g]; r=list(w[::-1]); n=0
        while True:
            if not r: return ('ask',s,l)
            t=o.T[(s,r[-1])]; n+=1
            if t is None or n>2000: return None if t is None else 1/0
            s=t[2]
            if t[1]: l.append(t[0]); r.pop()
            else:
                r[-1]=t[0]; r.append(l.pop())
                if not l: return ('pop',s,''.join(r[::-1]))
    def solve(o):
        while o.work:
            if len(o.claim)>o.mx or time.time()>o.end: return False
            k=o.work.pop(); s,w,g=k; res=set(o.claim[k])
            for w0 in ([w] if w else '01'):
                r=o.run(s,w0,g)
                if r and r[0]=='pop': res.add((r[1],r[2][:o.K]))
                elif r:
                    cur={(r[1],'')}
                    for x in r[2][::-1]: cur=set().union(*[o.need((a,b,x),k) for a,b in cur]) if cur else set()
                    res|=cur
            if len(res)>400: return False
            n=frozenset(merge(res))
            if n!=o.claim[k]: o.claim[k]=n; o.work.extend(o.users[k])
        return True
def crossings(T,p):
    # wave of any state set going right over u^inf leaving w^inf, |u|=p : find all (state cycle) by running finite block
    out=set()
    n=6*max(1,12//p)
    for u in itertools.product('01',repeat=p):
        u=''.join(u)
        for q in range(6):
            s=q; l=[]; r=list((u*n)[::-1]); st=0; ok=True
            while r and st<4000:
                t=T[(s,r[-1])]; st+=1
                if t is None: ok=False;break
                s=t[2]
                if t[1]: l.append(t[0]); r.pop()
                else:
                    r[-1]=t[0]
                    if not l: ok=False;break
                    r.append(l.pop())
            if not ok or r: continue
            L=''.join(l)
            tail=L[len(L)//2:]
            for m in range(1,7):
                if len(tail)>=2*m and tail==(tail[-m:]*(len(tail)//m+1))[-len(tail):]:
                    out.add((s,tail[-m:],u)); break
    return out
def job(tm):
    best=[]; end=time.time()+LIM
    for mir in (False,True):
        T=table(tm,mir); walls=defaultdict(set)
        for p in (1,2,3,4,5,6):
            for (s,w,u) in crossings(T,p): walls[w].add(s)
        for w,Q in walls.items():
            if time.time()>end: break
            c=C(T,KEEP,3000); c.end=min(end,time.time()+LIM/4)
            cur={(q,'') for q in Q}; 
            try:
                sizes=[]
                for i in range(10*max(1,6//len(w))):
                    for x in w[::-1]:
                        for a,b in cur: c.need((a,b,x),None)
                        if not c.solve(): raise OverflowError
                        cur=set().union(*[c.claim[(a,b,x)] for a,b in cur]) if cur else set()
                    sizes.append(len(cur))
                    if not cur: break
            except (OverflowError,ZeroDivisionError): continue
            best.append((len(cur),'L' if not mir else 'R',w,len(c.claim),sorted(('ABCDEF'[a],b) for a,b in cur)[:3]))
    return tm,best
LIM=float(sys.argv[2]) if len(sys.argv)>2 else 4
if __name__=='__main__':
    L=[l.split()[0] for l in open(os.path.join(HERE, '..', '..', 'BB6_holdouts_515.txt')) if l.strip()]
    a,b=map(int,sys.argv[1].split('-')); t0=time.time()
    with mp.Pool(3) as P:
        for tm,best in P.imap(job,L[a:b]):
            print(tm,best,flush=True)
