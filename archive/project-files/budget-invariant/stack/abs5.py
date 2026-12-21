# abstract BFS: window W exact tokens + 'R' remainder (language LR) ; top K levels
import random, sys, pickle
from sim import ev
from canon import canon
from collections import deque, Counter
random.seed(int(sys.argv[1])); SAMP=int(sys.argv[2]); K=int(sys.argv[3]); NSTART=int(sys.argv[4]); W=int(sys.argv[5])
def vc(x): return x if x<10 else ('e' if x%2==0 else 'o')
def nc(n): return n if n<8 else ('E' if n%2==0 else 'O')
def mc(m): return min(m,6)
def cv(c): return c if isinstance(c,int) else random.choice([10,12,14,22,40] if c=='e' else [11,13,15,23,41])
def cn(c): return c if isinstance(c,int) else random.choice([8,10,12,20] if c=='E' else [9,11,13,21])
def cm(c): return c if c<6 else random.choice([6,7,8,9,12,20,33])
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(3,10)
    return (n,random.choice([0,1,2,3,4,5,6,7,9,14,30]))
def LR(prev,t):
    for x in t:
        if x==0 and not (isinstance(prev,int) and prev>=7): return False
        prev=x
    return True
def gen_tail(prev):
    t=[]
    for _ in range(random.randint(1,6)):
        x=random.choice([0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,20,21])
        if x==0 and prev<7: x=random.choice([1,3,5,9])
        t.append(x); prev=x
    while t and t[-1]==0: t.pop()
    return t
def absS(s,r):
    top=tuple((nc(n),mc(m)) for n,m in s[:K])
    q=tuple(vc(x) for x in r[:W])+(('R',) if len(r)>W else ())
    return (top,len(s)>K,q)
def conc(A):
    top,more,q=A
    s=[(cn(n),cm(m)) for n,m in top]
    if more: s+=[lev() for _ in range(random.randint(1,4))]
    if canon(s)!=s: return None
    r=[cv(t) for t in q if t!='R']
    if q and q[-1]=='R':
        t=gen_tail(r[-1] if r else 9)
        if not t: return None
        r+=t
    while r and r[-1]==0: r.pop()
    return s,r
bad=lambda s,r: s[0]==(0,0) and len(s)>1 and s[1][0]==2 and r and r[0]>=1
seen={}; Q=deque()
for _ in range(NSTART):
    s=canon([(0,0)]+[(2,random.choice([0,1,2,3,4,5,6,7,8,9,11,12,15,20])) for _ in range(random.randint(1,8))]+[lev() for _ in range(random.randint(0,4))])
    if not(s[0]==(0,0) and len(s)>1 and s[1][0]==2): continue
    o=ev(s,[])
    if o is None or not o[1]: continue
    a=absS(*o)
    if a not in seen: seen[a]=None; Q.append(a)
print('starts',len(seen),flush=True)
it=0; nbad=0; nunk=0; ntail=0; tex=[]
while Q:
    A=Q.popleft(); it+=1
    for _ in range(SAMP):
        c=conc(A)
        if not c or not c[1]: continue
        s,r=c
        o=ev(s,r)
        if o is None: nunk+=1; continue
        s2,r2=o
        if not r2: continue
        if bad(s2,r2):
            nbad+=1
            if nbad<=5: print('BAD',A,(s,r),'->',o,flush=True)
            continue
        if len(r2)>W and not LR(r2[W-1],r2[W:]):
            ntail+=1
            if len(tex)<40: tex.append((A,(s,r),o)); print("TAILV",(s,r),"->",o,flush=True)
        B=absS(s2,r2)
        if B not in seen: seen[B]=A; Q.append(B)
    if it%10000==0: print('it',it,'seen',len(seen),'Q',len(Q),'bad',nbad,'unk',nunk,'tailviol',ntail,flush=True)
print('done it',it,'seen',len(seen),'bad',nbad,'unk',nunk,'tailviol',ntail)
for t in tex: print('TAILV',t)
pickle.dump(seen,open(f'abs5_W{W}_{sys.argv[1]}.pkl','wb'))
