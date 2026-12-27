"""Is the halt excluded by the local shape of the tape?  Tapes built from neighbourhoods of the run, grown to a closed set.

Read the tape at each visit of the head to the blank right end as a list of entries (len, mult), as in ws.py; replace a
length of at least 16 and a multiplicity of at least 3 by N.  Collect the windows of K neighbouring entries of the real
run.  Then again and again: build a random tape from these windows (random numbers for N), run it, and add the windows
it shows.  If the set stops growing and no tape halts, it is a candidate for an invariant; a halt shows that windows of
K entries do not exclude the halt.  Prints halting tapes with entries dropped from the left while they still halt.

usage: python3 gramtest.py K SECONDS_REAL_RUN SECONDS_TEST SEED      (results in ../README.md)
"""
import random
import sys
import time

from cyc import *  # noqa: F403
M='1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC'
K=int(sys.argv[1]); T1=float(sys.argv[2]); T2=float(sys.argv[3]); random.seed(int(sys.argv[4])); MT=3
def kk(l,m): return ('N' if l>=16 else l, 'N' if m>=MT else m)
def norm(L): return ('^',)*(K-1)+tuple(kk(l,m) for l,m in L)+('$',)
G=set();nxt={}
def grams(L):
    x=norm(L); return [x[i:i+K] for i in range(len(x)-K+1)]
def add(g):
    if g not in G: G.add(g); nxt.setdefault(g[:-1],[]).append(g[-1]); return 1
    return 0
a=Sim(M);ac=Acc(a);t0=time.time();n=0
while ac.step():
    if not a.R and a.d==1:
        n+=1
        for g in grams(a.L): add(g)
    if n%256==0 and time.time()-t0>T1: break
n0=len(G); print('K',K,'real grams',n0,'ends',len({g[-3:] for g in G if g[-1]=='$'}),flush=True)
def rnd():
    while True:
        c=('^',)*(K-1);L=[]
        while len(L)<40:
            s=random.choice(nxt[c])
            if s=='$': return L
            L.append([random.randint(16,120) if s[0]=='N' else s[0], random.randint(MT,40) if s[1]=='N' else s[1]]); c=(c+(s,))[1:]
t0=time.time();r=h=0;tp=t0;ex=[];w=0
while time.time()-t0<T2:
    L=rnd(); r+=1; s=Sim(M); s.L=[e[:] for e in L]; s.st=1; s.rules=a.rules; A=Acc(s); seen=set()
    for i in range(8000):
        if not A.step(): break
        if not s.R and s.d==1: seen.update(grams(s.L))
    if s.halted: h+=1; ex.append(L)
    else:
        w+=sum(add(g) for g in seen)
    if time.time()-tp>T2/10: print(r,'halts',h,'grams',len(G),'ends',len({g[-3:] for g in G if g[-1]=='$'}),flush=True); tp=time.time()
def halts(L):
    s=Sim(M); s.L=[e[:] for e in L]; s.st=1; s.rules=a.rules; A=Acc(s)
    for i in range(8000):
        if not A.step(): break
    return s.halted
for L in ex[:8]:
    while len(L)>1 and halts(L[1:]): L=L[1:]
    print('min',fmt(L))
