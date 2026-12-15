"""Do the three round-map tables extend to the top end? (15 December 2026, observed)

usage: ../engine/rules 300000 full > log.txt; python3 topend.py log.txt

Counts levels with 0 or 1 blocks as levels too: above the highest level with at least 2 blocks, a block D(3j) one or
two levels up starts a sparse level. Gaps then run between present levels ('|skipN' marks N empty levels between,
'ABSENT' a level with no block). For rounds where the sweep paired every level with at least 2 blocks, it rebuilds the
eaten, loss and gap tables of roundmap.py over all levels and reports how many cases fall under keys with more than
one outcome, split into the top two levels ('top') and the rest ('in').
"""
import sys,re,collections; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import roundmap as rm
ev=rm.load(sys.argv[1]); R=rm.rounds(ev); A=[rm.levels(ev,r) for r in R]; T=[rm.tape(ev,r) for r in R]
def parse(t):
    """return dict j -> (pos, count) for block runs, descending, monotone; levels 1.. ; reservoir excluded"""
    # bottom up: reservoir = last D0 run
    q=len(t)-1
    while q>=0 and not (t[q][0]==0 and t[q][1]>=2): q-=1
    pos={0:(q,t[q][1])}; cur=0
    for i in range(q-1,-1,-1):
        a,k=t[i]
        if a%3==0 and a>0 and a//3 in (cur+1,cur+2,cur+3):
            if a//3==cur+1 or k>=1:
                # accept only if next level up (allow skipping 1-2 empty levels)
                j=a//3
                if j in pos: continue
                pos[j]=(i,k); cur=j
        elif a%3==0 and a>0 and a//3==cur and pos[cur][0]==i+1:
            pos[cur]=(i,pos[cur][1]+k)
    return pos
def absg(v,j):
    out=[]
    for q,(a,k) in enumerate(v):
        if a==3*j-1: s='h'
        elif a==3*j-2: s='h-1'
        elif a==3*j-4: s='hb'
        elif a==3*j-5: s='hb-'
        elif a<=4: s=str(a)
        else: s='X%d'%(a%3)
        out.append(s+(f"^{k}" if k>1 else ''))
    return ' '.join(out)


def parse(t):
    q0=max((q for q,(a,k) in enumerate(t) if a==0 and k>=2), default=None)
    if q0 is None: return {}
    ok={0:(q0,t[q0][1])}; j=0; q=q0
    while True:
        c=[i for i in range(q-1,-1,-1) if t[i][0]==3*(j+1) and t[i][1]>=2]
        if not c: break
        j+=1; q=c[0]; ok[j]=(q,t[q][1])
    cur=j
    for i in range(q-1,-1,-1):
        a,k=t[i]
        if a%3==0 and a>0 and cur+1<=a//3<=cur+2:
            ok[a//3]=(i,k); cur=a//3
    return ok

P=[parse(t) for t in T]
def gap(n,j):
    p=P[n]
    if j not in p: return 'ABSENT'
    below=[i for i in p if i<j]
    if not below: return None
    jb=max(below)
    return absg(T[n][p[j][0]+1:p[jb][0]],j)+('' if jb==j-1 else f' |skip{j-jb-1}')
def cnt(n,j): return P[n][j][1] if j in P[n] else 0
def xval(n,j):
    r=R[n]; sw=[ev[k][1] for k in r['sw']]
    for t in sw:
        m=re.match(r'MR_pairs D(\d+)\^(\d+)',t)
        if m and int(m.group(1))==3*j: return int(m.group(2))
    c=cnt(n,j)
    if c==0: return 0
    if any(re.match(r'MR_def\d D\d+ D%d$'%(3*j),t) for t in sw): return c-1
    return c
SMALL=int(sys.argv[2]) if len(sys.argv)>2 else 1
def cv(x): return x if x<=SMALL else 'p%d'%(x%2)
X=[{j:xval(n,j) for j in range(0,(max(P[n]) if P[n] else 0)+3)} for n in range(len(R))]
tabs={k:collections.defaultdict(collections.Counter) for k in ('eaten','loss','gap')}
def good(n):
    if not P[n]: return False
    Ji=max(j for j,(q,k) in P[n].items() if k>=2)
    return all(j in A[n] for j in range(1,Ji+1))
for n in range(len(R)-1):
    J=max(P[n]) if P[n] else 0
    if not (good(n) and good(n+1)): continue
    for j in range(1,J+2):
        reg='top' if j>=J-1 else 'in'
        x=X[n]; d=cnt(n,j)-x[j]
        tabs['eaten'][(gap(n,j+1),cv(x[j+1]),cv(cnt(n,j)))][(reg,d)]+=1
        tabs['loss'][(cv(x[j]),cv(x[j+1]),gap(n,j+1))][(reg,x[j]//2-cnt(n+1,j+1))]+=1
        tabs['gap'][(gap(n,j),cv(x[j]),cv(x[j-1]))][(reg,gap(n+1,j+1))]+=1
for nm,t in tabs.items():
    nd=[k for k,v in t.items() if len({o for _,o in v})>1]
    cases=sum(sum(v.values()) for v in t.values())
    topc=sum(c for v in t.values() for (r,_),c in v.items() if r=='top')
    topnd=sum(c for k in nd for (r,_),c in t[k].items() if r=='top')
    print(nm,'keys',len(t),'cases',cases,'nondet keys',len(nd),'in nondet',sum(sum(t[k].values()) for k in nd),'| top cases',topc,'top in nondet',topnd)
    for k in sorted(nd,key=lambda k:-sum(t[k].values()))[:4]: print('   ',k,dict(t[k]))
