# abstract BFS with lazy tokens. state = (top levels (<=K, abstract), moreS flag, queue tokens)
# queue tokens: ints 0..9, 'e','o' (>=10 by parity), 'T' = arbitrary entries >=1 then end (only last token)
import random, sys, pickle
from sim import ev
from tab import run
from canon import canon
from collections import deque, Counter
random.seed(int(sys.argv[1])); SAMP=int(sys.argv[2]); K=int(sys.argv[3]); NSTART=int(sys.argv[4])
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
def tailvals():
    t=[]
    for _ in range(random.randint(0,4)): t.append(random.choice([1,1,2,2,3,4,5,6,7,8,9,10,11,15,20]))
    return t
def absS(s,r,tail_len):
    # tail_len: number of trailing entries of r that are untouched tail (still arbitrary)
    top=tuple((nc(n),mc(m)) for n,m in s[:K])
    q=tuple(vc(x) for x in r[:len(r)-tail_len])+(('T',) if tail_len>0 else ())
    return (top,len(s)>K,q)
def conc(A):
    top,more,q=A
    s=[(cn(n),cm(m)) for n,m in top]
    if more: s+=[lev() for _ in range(random.randint(1,4))]
    r=[]; tl=0
    for t in q:
        if t=='T': tv=tailvals(); r+=tv; tl=len(tv)
        else: r.append(cv(t))
    if canon(s)!=s: return None
    while r and r[-1]==0: r.pop(); tl=max(0,tl-1)
    return s,r,tl
bad=lambda s,r: s[0]==(0,0) and len(s)>1 and s[1][0]==2 and r and r[0]>=1
# starts: flips of random chains with arbitrary tail: the deepest entries are explicit, rest tail
seen={}; Q=deque()
starts=[]
for _ in range(NSTART):
    ch=[random.choice([0,1,2,3,4,5,6,7,8,9,11,12,15,20]) for _ in range(random.randint(1,7))]
    s=canon([(0,0)]+[(2,c) for c in ch]+[lev() for _ in range(random.randint(0,4))])
    starts.append((s,[]))
outs=[ev(*c) for c in starts]
for c,o in zip(starts,outs):
    if o is None or isinstance(o,str) or not o[1]: continue
    # entries beyond the first 3 are "tail-like" (c+1>=1)
    s2,r2=o; tl=max(0,len(r2)-3) if all(x>=1 for x in r2[3:]) else 0
    a=absS(s2,r2,tl)
    if a not in seen: seen[a]=None; Q.append(a)
print('starts',len(seen),flush=True)
it=0; nbad=0; nunk=0
while Q:
    A=Q.popleft(); it+=1
    for _ in range(SAMP):
        c=conc(A)
        if not c or not c[1]: continue
        s,r,tl=c
        o=ev(s,r)
        if o is None: nunk+=1; continue
        s2,r2=o
        if not r2: continue
        if bad(s2,r2):
            nbad+=1
            if nbad<=5: print('BAD',A,(s,r),'->',o,flush=True)
            continue
        # how many trailing entries are still untouched tail: those equal to the tail values at the end of r
        k=0
        while k<min(tl,len(r2)) and r2[-1-k]==r[-1-k]: k+=1
        B=absS(s2,r2,k)
        if B not in seen: seen[B]=A; Q.append(B)
    if it%5000==0: print('it',it,'seen',len(seen),'Q',len(Q),'bad',nbad,'unk',nunk,flush=True)
    if len(seen)>600000: print('too many'); break
print('done it',it,'seen',len(seen),'bad',nbad,'unk',nunk)
pickle.dump(seen,open(f'abs3_{K}_{sys.argv[1]}.pkl','wb'))
