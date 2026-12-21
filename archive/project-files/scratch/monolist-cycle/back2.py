import sys
# backward search from "creation of 111 right of head" patterns, pruning predecessors that violate I1 on known cells.
m=sys.argv[1]; depth=int(sys.argv[2])
T={}
for qi,part in enumerate(m.split('_')):
    for b in (0,1):
        tr=part[3*b:3*b+3]
        T[(qi,b)]=None if tr[0]=='-' else (int(tr[0]),1 if tr[1]=='R' else -1,'ABCDEF'.index(tr[2]))
D=3
def violates(s,cells):
    # 111 among known cells at offsets >=0, except state D with run starting at offset 0
    for o in sorted(cells):
        if o<0: continue
        if cells.get(o)==1 and cells.get(o+1)==1 and cells.get(o+2)==1:
            if o==0 and s==D: continue
            return True
    return False
def pre(cfg):
    s2,cells=cfg
    res=[]
    for (s,r),tr in T.items():
        if tr is None or tr[2]!=s2: continue
        w,d,_=tr; p=-d
        if cells.get(p,w)!=w: continue
        nc=dict(cells); nc[p]=r
        nc={k-p:v for k,v in nc.items()}
        if violates(s,nc): continue
        res.append((s,nc))
    return res
def show(c):
    s,cells=c; lo=min(min(cells),0);hi=max(max(cells),0)
    return ''.join(('%s>'%'ABCDEF'[s] if i==0 else '')+(str(cells[i]) if i in cells else '.') for i in range(lo,hi+1))
C,F=2,5
start=[(C,{0:0,1:1,2:1}),(F,{-1:1,0:0,1:1}),(F,{0:0,1:1,2:1})]
frontier=start
def key(c): return (c[0],tuple(sorted(c[1].items())))
for d in range(depth):
    nf=[];seen=set()
    for c in frontier:
        for p in pre(c):
            k=key(p)
            if k not in seen: seen.add(k); nf.append(p)
    # check initial config: state A, all cells 0
    for c in nf:
        if c[0]==0 and all(v==0 for v in c[1].values()): print('MATCHES INITIAL at depth',d+1,show(c))
    print(d+1,len(nf)); sys.stdout.flush()
    frontier=nf
    if not nf: print('TREE DIES at depth',d+1); break
for c in frontier[:30]: print(show(c))
