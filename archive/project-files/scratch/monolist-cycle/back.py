import sys
m=sys.argv[1]; depth=int(sys.argv[2])
T={}
for qi,part in enumerate(m.split('_')):
    for b in (0,1):
        tr=part[3*b:3*b+3]
        T[(qi,b)]=None if tr[0]=='-' else (int(tr[0]),1 if tr[1]=='R' else -1,'ABCDEF'.index(tr[2]))
def pre(cfg):
    s2,cells=cfg  # head at 0
    res=[]
    for (s,r),tr in T.items():
        if tr is None or tr[2]!=s2: continue
        w,d,_=tr
        p=-d  # previous head position relative
        if cells.get(p,w)!=w: continue
        nc=dict(cells); nc[p]=r
        # shift so head at 0
        nc={k-p:v for k,v in nc.items()}
        res.append((s,nc))
    return res
def show(c):
    s,cells=c; lo=min(cells);hi=max(cells)
    return ''.join(('[%s'%'ABCDEF'[s] if i==0 else '')+(str(cells[i]) if i in cells else '.')+(']' if i==0 else '') for i in range(min(lo,0),max(hi,0)+1))
start=[(s,{0:b}) for (s,b),tr in T.items() if tr is None]
frontier=[(c,[]) for c in start]
seen=0
for d in range(depth):
    nf=[]
    for c,h in frontier:
        for p in pre(c): nf.append((p,h+[c]))
    print(d+1,len(nf))
    frontier=nf
    if not nf: print('closed: no predecessors at depth',d+1); break
for c,h in frontier[:int(sys.argv[3]) if len(sys.argv)>3 else 10]: print("P",show(c))
