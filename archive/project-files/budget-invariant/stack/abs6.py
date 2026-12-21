# least fixpoint on zero-context language for the queue remainder R (beyond window W)
import random, sys, pickle
from sim import ev
from canon import canon
from collections import deque, Counter
seed=int(sys.argv[1]); SAMP=int(sys.argv[2]); K=2; NSTART=int(sys.argv[3]); W=int(sys.argv[4]); CAP=int(sys.argv[5])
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
VALS=list(range(10))+['e','o']
A=set((q,p) for q in VALS+['S'] for p in VALS if (isinstance(p,str) or p>=7))
if len(sys.argv)>6: A|=pickle.load(open(sys.argv[6],'rb'))
def ctxs(prev2,prev,t):
    out=[]
    for x in t:
        if x==0: out.append((vc(prev2) if prev2 is not None else 'S', vc(prev)))
        prev2,prev=prev,x
    return out
def gen_tail(prev2,prev):
    t=[]
    for _ in range(random.randint(1,6)):
        x=random.choice([0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,20,21])
        if x==0 and ((vc(prev2) if prev2 is not None else 'S'),vc(prev)) not in A: x=random.choice([1,3,5,9])
        t.append(x); prev2,prev=prev,x
    while t and t[-1]==0: t.pop()
    return t
def absS(s,r):
    top=tuple((nc(n),mc(m)) for n,m in s[:K])
    q=tuple(vc(x) for x in r[:W])+(('R',) if len(r)>W else ())
    return (top,len(s)>K,q)
def conc(Ast):
    top,more,q=Ast
    s=[(cn(n),cm(m)) for n,m in top]
    if more: s+=[lev() for _ in range(random.randint(1,4))]
    if canon(s)!=s: return None
    r=[cv(t) for t in q if t!='R']
    if q and q[-1]=='R':
        t=gen_tail(r[-2] if len(r)>1 else None, r[-1] if r else 9)
        if not t: return None
        r+=t
    while r and r[-1]==0: r.pop()
    return s,r
bad=lambda s,r: s[0]==(0,0) and len(s)>1 and s[1][0]==2 and r and r[0]>=1
random.seed(seed)
seen={}; Qu=deque()
for _ in range(NSTART):
    s=canon([(0,0)]+[(2,random.choice([0,1,2,3,4,5,6,7,8,9,11,12,15,20])) for _ in range(random.randint(1,8))]+[lev() for _ in range(random.randint(0,4))])
    if not(s[0]==(0,0) and len(s)>1 and s[1][0]==2): continue
    o=ev(s,[])
    if o is None or not o[1]: continue
    a=absS(*o)
    if a not in seen: seen[a]=None; Qu.append(a)
it=0; nbad=0; newA=Counter()
while Qu and len(seen)<CAP:
    St=Qu.popleft(); it+=1
    for _ in range(SAMP):
        c=conc(St)
        if not c or not c[1]: continue
        s,r=c
        o=ev(s,r)
        if o is None: continue
        s2,r2=o
        if not r2: continue
        if bad(s2,r2):
            nbad+=1
            if nbad<=5: print('BAD',St,(s,r),'->',o,flush=True)
            continue
        if len(r2)>W:
            for cx in ctxs(r2[W-2] if W>=2 else None, r2[W-1], r2[W:]):
                if cx not in A: newA[cx]+=1
        B=absS(s2,r2)
        if B not in seen: seen[B]=St; Qu.append(B)
print('it',it,'seen',len(seen),'Q',len(Qu),'bad',nbad,'A',len(A),'newA',sorted(newA.items(),key=str))
pickle.dump(A|set(newA),open('abs6_A.pkl','wb'))
