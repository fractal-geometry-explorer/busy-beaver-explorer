import random, sys, pickle
from sim import ev
from canon import canon
from tab import run
from collections import defaultdict, Counter
random.seed(int(sys.argv[1])); ROUNDS=int(sys.argv[2]); PER=int(sys.argv[3])
def vc(x): return x if x<10 else ('e' if x%2==0 else 'o')
def nc(n): return n if n<6 else ('E' if n%2==0 else 'O')
def mc(m): return min(m,4)
def topc(s):
    t=(nc(s[0][0]),mc(s[0][1]))
    if s[0][0] in (0,2) and len(s)>1: return t+((nc(s[1][0]),mc(s[1][1])),)
    return t+(None if len(s)>1 else 'B',)
W=int(sys.argv[4])
def feat(s,r):
    fr=(topc(s),)+tuple(vc(r[i]) if i<len(r) else 'E' for i in range(W))
    mids=set()
    for i in range(W,len(r)):
        if r[i]==0: mids.add((vc(r[i-1]), vc(r[i+1]) if i+1<len(r) else 'E'))
    return fr,mids
F=set(); M=set()
E=pickle.load(open('pev_7.pkl','rb'))
for (s,r),o in E:
    f,m=feat(s,r); F.add(f); M|=m
print('init fronts',len(F),'mids',len(M))
def inL(s,r):
    f,m=feat(s,r); return f in F and m<=M
def conc_v(c):
    if isinstance(c,int): return c
    return random.choice([10,12,14,20,40]) if c=='e' else random.choice([11,13,15,21,41])
def conc_n(c):
    if isinstance(c,int): return c
    return random.choice([6,8,10,20]) if c=='E' else random.choice([7,9,11,21])
def conc_m(c): return c if c<4 else random.choice([4,5,6,7,9,14,30])
def lev():
    k=random.random()
    n=2 if k<0.4 else 0 if k<0.55 else random.randint(3,10)
    return (n,random.choice([0,1,2,3,4,5,6,7,9,14,30]))
Fl=sorted(F,key=str); Ml=sorted(M,key=str)
def sample():
    f=random.choice(Fl)
    t=f[0]; s=[(conc_n(t[0]),conc_m(t[1]))]
    if t[2]=='B': pass
    elif t[2] is None: s+=[lev() for _ in range(random.randint(1,4))]
    else: s+=[(conc_n(t[2][0]),conc_m(t[2][1]))]+[lev() for _ in range(random.randint(0,4))]
    r=[conc_v(c) for c in f[1:] if c!='E']
    if len(r)==W and random.random()<0.7:
        for _ in range(random.randint(1,5)):
            if random.random()<0.25 and Ml:
                p,q=random.choice(Ml)
                r[-1:]=[conc_v(p)]; r.append(0)
                if q!='E': r.append(conc_v(q))
                else: break
            else: r.append(random.choice([1,2,3,4,5,6,7,8,9,11,12,20]))
    while r and r[-1]==0: r.pop()
    sc=canon(s)
    if sc!=s: return None
    return s,r
bad=lambda s,r: s[0]==(0,0) and len(s)>1 and s[1][0]==2 and r and r[0]>=1
for rd in range(ROUNDS):
    cf=[c for c in (sample() for _ in range(PER)) if c and c[1] and inL(*c)]
    newF=0; newM=0; unk=0; badc=0; outs=[]
    for c in cf:
        o=ev(*c)
        if o is None: unk+=1; outs.append((c,None)); continue
        if not o[1]: continue
        if bad(*o): badc+=1; print('  BAD',c,'->',o); continue
        f,m=feat(*o)
        if f not in F: F.add(f); newF+=1
        if not m<=M: newM+=len(m-M); M|=m
    Fl=sorted(F,key=str); Ml=sorted(M,key=str)
    print('round',rd,'samples',len(cf),'fronts',len(F),'mids',len(M),'newF',newF,'newM',newM,'unk',unk,'bad',badc,flush=True)
pickle.dump((F,M),open(f'lfix_W{W}.pkl','wb'))
