"""backwin: backward k-induction for side window invariants.

J = "every k-window strictly right of the head is in OKR, every kl-window strictly left of it is in OKL" (windows
from rwin.c / lwin.c).  J can only break where a step writes the cell next to the head; those local patterns are the
start set.  The search runs the exact predecessor relation on partial configurations (head at 0, known cells), and
prunes every pattern whose known cells already break J: by induction on the first time J fails, such a pattern
cannot be a real configuration before the failure.  If the tree dies at depth d and no pattern of depth < d matches
the blank start, J holds on the whole run; since OKR contains no 111, the machines of the 1RB---_0RC0LF table then
never halt.  On 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC it does not die (k = 6..10; about x1.25 per level).

usage: python3 backwin.py MACHINE DEPTH OKR.txt OKL.txt MAXFRONTIER
"""
import sys,itertools
m=sys.argv[1]; depth=int(sys.argv[2]); OKR=set(l.strip() for l in open(sys.argv[3]) if l.strip()); OKL=set(l.strip() for l in open(sys.argv[4]) if l.strip()); maxn=int(sys.argv[5])
k=len(next(iter(OKR))); kl=len(next(iter(OKL)))
T={}
for qi,part in enumerate(m.split('_')):
    for b in (0,1):
        tr=part[3*b:3*b+3]
        T[(qi,b)]=None if tr[0]=='-' else (int(tr[0]),1 if tr[1]=='R' else -1,'ABCDEF'.index(tr[2]))
def violates(cells):
    for o in cells:
        if o>=1 and all((o+j) in cells for j in range(k)):
            if ''.join(str(cells[o+j]) for j in range(k)) not in OKR: return True
        if o<=-1 and all((o-j) in cells for j in range(kl)):
            if ''.join(str(cells[o-kl+1+j]) for j in range(kl)) not in OKL: return True
    return False
def pre(cfg):
    s2,cells=cfg; res=[]
    for (s,r),tr in T.items():
        if tr is None or tr[2]!=s2: continue
        w,d,_=tr; p=-d
        if cells.get(p,w)!=w: continue
        nc=dict(cells); nc[p]=r
        nc={kk-p:v for kk,v in nc.items()}
        if violates(nc): continue
        res.append((s,nc))
    return res
def show(c):
    s,cells=c; lo=min(min(cells),0);hi=max(max(cells),0)
    return ''.join(('%s>'%'ABCDEF'[s] if i==0 else '')+(str(cells[i]) if i in cells else '.') for i in range(lo,hi+1))
assert not any('111' in x for x in OKR)
start=[]
for (s,r),tr in T.items():
    if tr is None: continue
    w,d,_=tr
    if d==-1:
        for tail in itertools.product((0,1),repeat=k-1):
            win=str(w)+''.join(map(str,tail))
            if win in OKR: continue
            cells={0:r}; cells.update({1+j:v for j,v in enumerate(tail)})
            if not violates(cells): start.append((s,cells))
    else:
        for head in itertools.product((0,1),repeat=kl-1):
            win=''.join(map(str,head))+str(w)
            if win in OKL: continue
            cells={0:r}; cells.update({-(kl-1)+j:v for j,v in enumerate(head)})
            if not violates(cells): start.append((s,cells))
print('start patterns',len(start)); sys.stdout.flush()
frontier=start
def key(c): return (c[0],tuple(sorted(c[1].items())))
for d in range(depth):
    for c in frontier:
        if c[0]==0 and all(v==0 for v in c[1].values()): print('MATCHES INITIAL at depth',d,show(c))
    nf=[];seen=set()
    for c in frontier:
        for p in pre(c):
            kk=key(p)
            if kk not in seen: seen.add(kk); nf.append(p)
    print(d+1,len(nf)); sys.stdout.flush()
    frontier=nf
    if not nf: print('TREE DIES at depth',d+1); break
    if len(nf)>maxn: print('too big'); break
for c in frontier[:10]: print(show(c))
