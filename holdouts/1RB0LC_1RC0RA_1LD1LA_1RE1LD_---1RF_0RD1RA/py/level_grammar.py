"""level_grammar.py: README step 9 (no arguments, about 20 s)."""
# random words W, right sides 1010 + levels from the grammar; how often does the machine halt?
import random,collections,sys
M = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"
T = {("ABCDEF"[q], y): (int(M[q*7+y*3]), 1 if M[q*7+y*3+1] == "R" else -1, M[q*7+y*3+2]) for q in range(6) for y in (0, 1) if M[q*7+y*3+2] != "-"}
from concurrent.futures import ProcessPoolExecutor as P
def G(rng):
    n=rng.choice([0,0,1,1,2,3]); th=lambda:rng.choice([3,3,3,7,7,11])
    b=[(1,th()) for _ in range(n)]
    if b and rng.random()<.25: b[rng.randrange(len(b))]=(1,rng.choice([4,8]))
    r=rng.randint(0,9)
    if r==0:
        if b and b[-1][1]%4!=3: b.append((1,3))
        return b,2          # empty last run: double zero
    return b+[(1,r)],1
def job(seed):
    rng=random.Random(seed); C=collections.Counter(); ex=[]
    for _ in range(3500):
        W=[rng.randint(1,rng.choice([3,3,8])) for _ in range(rng.randint(1,5))]
        if rng.random()<.5: W=[rng.choice([1,3,5]) if i%2==0 else rng.choice([2,3]) for i in range(rng.choice([1,3,5]))]
        r=[1,0,1]; desc=[]
        m=rng.randint(1,3)
        for i in range(m):
            b,g=G(rng); desc.append((tuple(v for _,v in b),g))
            for a,v in b: r+=[0]*a+[1]*v
            r+=[0]*g+[1]; ns=2 if i==m-1 else rng.randint(2,4)
            r+=[0,1]*(ns-1)
        l=[]
        for u in W: l+=[1]*u+[0]
        l.pop(); off=80; t=[0]*off+l+r+[0]*200; h=off+len(l)-1; s='A'; res='ok'
        for n in range(3000):
            if (s,t[h]) not in T: res='HALT'; break
            w,d,s=T[s,t[h]]; t[h]=w; h+=d
            if h<3 or h>len(t)-3: break
        ov=len(W)%2==1 and all(u%2 for u in W[::2]) and all(u in(2,3) for u in W[1::2])
        C[res,'ovf' if ov else 'safe word']+=1
        if res=='HALT': ex.append((desc,W,n))
    return C,ex
if __name__=='__main__':
    with P(4) as p: rs=list(p.map(job,range(8)))
    print(sum((r[0] for r in rs),collections.Counter())); ex=sum((r[1] for r in rs),[])
    ex.sort(key=lambda e:(sum(len(d[0])+1 for d in e[0]),sum(map(sum,(d[0] for d in e[0])))))
    seen=set()
    for d,W,n in ex:
        k=str(d)
        if k in seen: continue
        seen.add(k); print(d,W,n)
        if len(seen)>45: break
