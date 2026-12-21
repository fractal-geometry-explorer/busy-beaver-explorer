import sys
# Backward closure from right-side window creation, pruning by right-side window invariant J (offsets>=1, k-windows in OK set).
m=sys.argv[1]; depth=int(sys.argv[2]); wfile=sys.argv[3]; maxn=int(sys.argv[4]) if len(sys.argv)>4 else 10**6
OK=set(l.strip() for l in open(wfile) if l.strip()); k=len(next(iter(OK)))
T={}
for qi,part in enumerate(m.split('_')):
    for b in (0,1):
        tr=part[3*b:3*b+3]
        T[(qi,b)]=None if tr[0]=='-' else (int(tr[0]),1 if tr[1]=='R' else -1,'ABCDEF'.index(tr[2]))
def violates(cells):
    # any fully-known k-window at offsets >=1 not in OK
    ks=[o for o in cells if o>=1]
    for o in ks:
        if all((o+j) in cells for j in range(k)):
            if ''.join(str(cells[o+j]) for j in range(k)) not in OK: return True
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
# creation patterns: left move (s,r) writing w: new right side offset1 = w, then old offsets 1..k-1 -> window w+old[1..k-1] not in OK.
start=[]
import itertools
for (s,r),tr in T.items():
    if tr is None or tr[1]!=-1: continue
    w=tr[0]
    for tail in itertools.product('01',repeat=k-1):
        win=str(w)+''.join(tail)
        if win in OK: continue
        cells={0:r}; 
        for j,ch in enumerate(tail): cells[1+j]=int(ch)
        if violates(cells): continue   # old config itself must satisfy J
        start.append((s,cells))
# halting patterns are covered (halt implies 111 on right side earlier) only if '111' never in OK windows:
assert not any('111' in x for x in OK), 'OK contains 111'
print('start patterns',len(start))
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
for c in frontier[:20]: print(show(c))
