# Lookahead driver: BFS over macro/scan moves to the next config where a .b (side-call batch) applies.
from driver import *
import time
def moves(c):
    out=[]
    for m in MAC_ORDER:
        c2=apply_macro(m,c)
        if c2 is not None: out.append((('m',m),c2))
    for s in SCANS:
        n=max_scan(s,c)
        if n:
            out.append((('s',s,n),use_scan(s,n,c)))
            n2=capped_scan(s,c)
            if n2 and n2!=n: out.append((('s',s,n2),use_scan(s,n2,c)))
    return out
def key(c): return (tuple(c[0]),tuple(c[1]),c[2],c[3])
import os
BFSN=int(os.environ.get("BFSN","600"))
FARK=int(os.environ.get("FARK","100000"))
def bfs(c, maxdepth=14, maxnodes=None):
    maxnodes=maxnodes or BFSN
    from collections import deque
    q=deque([(c,[])]); seen={key(c)}; nodes=0
    while q:
        x,path=q.popleft()
        if path:
            if glider(x): return path,x,'G'
            if x[2]==3:
                r=try_b(x)
                if r: return path+[r[0]],r[1],'B'
        if len(path)>=maxdepth: continue
        for cmd,y in moves(x):
            k=key(y)
            if k in seen: continue
            seen.add(k); nodes+=1
            if nodes>maxnodes: return None
            q.append((y,path+[cmd]))
    return None
def drive2(c,maxcmds,log=None):
    cmds=[]; fails=0
    while len(cmds)<maxcmds:
        if glider(c): return 'GLIDER',cmds,c
        r=try_b(c)
        if r: cmds.append(r[0]); c=r[1]; continue
        far=len(c[0])>FARK and len(c[1])>FARK
        res=None if far else bfs(c)
        if res:
            path,c,_=res; cmds.extend(path); continue
        fails+=1
        res,cm,c=drive(c,maxcmds=1)
        if res in ('HALT','GLIDER'): return res,cmds+cm,c
        cmds.extend(cm)
    return 'MAXCMDS',cmds,c
if __name__=="__main__":
    import sys
    c=CFGS[0] if sys.argv[1]=='A' else step(([],[],2,'R'))
    t0=time.time(); tot=0
    for it in range(int(sys.argv[2])):
        res,cmds,c=drive2(c,int(sys.argv[3]))
        tot+=len(cmds); kinds={}
        for x in cmds: kinds[x[0]]=kinds.get(x[0],0)+1
        print(it,res,tot,'size %.3e'%size(c),kinds,'%.0fs'%(time.time()-t0),flush=True)
        if res!='MAXCMDS': break
