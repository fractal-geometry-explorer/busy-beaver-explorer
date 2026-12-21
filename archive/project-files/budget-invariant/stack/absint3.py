# abstract BFS over wall-phase states (discovery tool, not sound)
import random, sys, pickle
from tab import run
from canon import canon
from collections import deque, Counter
random.seed(int(sys.argv[1])); NS=int(sys.argv[2]); KS=int(sys.argv[5]) if len(sys.argv)>5 else 3; JQ=int(sys.argv[3]) if len(sys.argv)>3 else 4
NC=[0,1,2,3,4,5,6]; MC=[0,1,2,3,4,5,6]; RC=[0,1,2,3,4,5,6,7]
def cn(x): return min(x,6)
def cr(x): return min(x,7)
def big(lo): return random.choice([lo,lo,lo+1,lo+2,lo+3,lo+5,lo+11,lo+30])
def conc_n(c): return big(6) if c==6 else c
def conc_m(c): return big(6) if c==6 else c
def conc_r(c): return big(7) if c==7 else c
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(3,10)
    return (n,random.choice([0,1,2,3,4,5,6,7,9,14,30]))
ZB=int(sys.argv[6]) if len(sys.argv)>6 else 4
def tailok(prev,tl):
    for x in tl:
        if x==0 and prev<ZB: return False
        prev=x
    return True
def absS(s,r):
    return (tuple((cn(n),cn(m)) for n,m in s[:KS]), len(s)>KS, tuple(cr(x) for x in r[:JQ]), len(r)>JQ)
def conc(A):
    st,more,q,qm=A
    s=[(conc_n(n),conc_m(m)) for n,m in st]
    if more: s+= [lev() for _ in range(random.randint(1,4))]
    r=[conc_r(x) for x in q]
    if qm:
        t=[]; prev=r[-1]
        for _ in range(random.randint(1,5)):
            x=random.choice([0,0,1,1,2,3,4,5,6,7,9,15,40])
            if x==0 and not (prev>=ZB): x=random.choice([1,2,3,5])
            t.append(x); prev=x
        r+=t
    return canon(s),r
# starts
starts=[]
for _ in range(NS):
    s=[(0,0)]+[(2,random.choice([0,1,2,3,4,5,6,7,9,12,20]))for _ in range(random.randint(1,5))]+[lev() for _ in range(random.randint(0,5))]
    starts.append((canon(s),[]))
out=run(starts)
seen={}; Q=deque()
for c,o in zip(starts,out):
    if o=='HALT': print('START HALT',c)
    if isinstance(o,tuple) and o[1]:
        a=absS(*o)
        if a not in seen: seen[a]=('start',c); Q.append(a)
print('start abs',len(seen))
SAMP=int(sys.argv[4]) if len(sys.argv)>4 else 20
halts=[]; it=0; tailbad=[]
while Q:
    batch=[Q.popleft() for _ in range(min(len(Q),2000))]
    cf=[]; src=[]
    for a in batch:
        for _ in range(SAMP):
            c=conc(a)
            if c[1]: cf.append(c); src.append(a)
    res=run(cf)
    for a,c,o in zip(src,cf,res):
        if o=='HALT': halts.append((a,c)); continue
        if isinstance(o,str): continue
        if not o[1]: continue
        tl=o[1][JQ:]
        if tl and not tailok(o[1][JQ-1],tl): tailbad.append((a,c,o))
        b=absS(*o)
        if b not in seen: seen[b]=(a,c); Q.append(b)
    it+=1
    print('iter',it,'seen',len(seen),'queue',len(Q),'halts',len(halts),flush=True)
    if len(seen)>400000: break
print('tailbad',len(tailbad)); [print(t) for t in tailbad[:8]]
pickle.dump(seen,open(f'abs_{sys.argv[1]}.pkl','wb'))
for h in halts[:10]:
    a,c=h; print('HALT from',a,c)
    # trace back
    x=a; k=0
    while x!='start' and k<12:
        p=seen[x]; print('   <-',p[0] if p[0]=='start' else p[0], p[1]); x=p[0]; k+=1
