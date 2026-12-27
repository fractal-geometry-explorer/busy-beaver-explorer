#!/usr/bin/env python3
"""Boundary game with a known sea: the tape is  ... 6 6 6 W 1^n.  A pass either restarts at the rightmost
empty run of W, or (if W has none left of the last turn) arrives through the sea in mode F = (B,4,0) or
O = (B,4,1), chosen by an adversary.  Weight of a pass = change of n.

Result (24 December 2026): inconclusive. The adversary can write ever longer words into W by choosing modes;
300,000 windows explored (up to 25 runs), no negative cycle among them, lowest potential -17, not closed."""
import os, sys
from collections import deque
_K = sys.argv[1] if len(sys.argv) > 1 else '8'
_argv, sys.argv = sys.argv, ['game.py', _K]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'game.py')).read().replace('\nmain()\n', '\n'))
sys.argv = _argv
SEA=[6]*40
CAP=int(sys.argv[2]) if len(sys.argv)>2 else 40
def canonW(full):
    m=len(full)
    while m>0 and full[m-1]==1: m-=1
    a=0
    while a<m and full[a]==6: a+=1
    return a,m
def succ(node):
    W,mode=node; W=list(W); res=[]
    if mode>=0:
        j=mode
        full=SEA+W; jj=j+len(SEA)
        starts=[(full[:jj-1],('B',add(full[jj-1],2),0),full[jj+1:],'dot')]
    else:
        starts=[(SEA[:-1]+[6],('B',4,0),W,'F'),(SEA[:-1]+[6],('B',4,1),W,'O')]
        # entering mode O at W requires W[0]>=1; mode O means the first 1 of the next run is used
        if W and W[0]==0: starts=starts[:1]
    for prefix,(st,p,e),rest,lab in starts:
        out,remaining,halted=run_pass(prefix,st,p,e,rest+[1]*T,[])
        if halted: res.append((None,0,lab+' HALT')); continue
        dots=[x for x,v in enumerate(out) if v==0]
        full=out+remaining
        a,m=canonW(full)
        dn=(len(full)-m)-T
        W2=tuple(full[a:m])
        j2=dots[-1]-a if dots and dots[-1]<m else -1
        if dots and dots[-1]<a: raise RuntimeError('dot in sea')
        res.append(((W2,j2),dn,lab))
    return res
def main():
    start=((),-1)
    nodes={start:0}; edges={}; dq=deque([start]); halts=[]; big=[]
    while dq:
        nd=dq.popleft()
        if len(nd[0])>CAP: big.append(nd); edges[nd]=[]; continue
        keep=[]
        for nd2,w,lab in succ(nd):
            if nd2 is None: halts.append((nd,lab)); continue
            keep.append((nd2,w,lab))
            if nd2 not in nodes: nodes[nd2]=len(nodes); dq.append(nd2)
        edges[nd]=keep
        if len(nodes)>300000: print('too many'); break
    N=len(nodes)
    print('nodes',N,'edges',sum(map(len,edges.values())),'halts',len(halts),'windows over cap',len(big),'max len',max(len(n[0]) for n in nodes))
    for b in big[:3]: print('  big:',b)
    dist={nd:0 for nd in nodes}; pred={}
    for it in range(N+2):
        ch=False
        for nd,s in edges.items():
            d=dist[nd]
            for nd2,w,lab in s:
                if d+w<dist[nd2]: dist[nd2]=d+w; pred[nd2]=(nd,w,lab); ch=True
        if not ch: print('NO NEGATIVE CYCLE; lowest potential',min(dist.values())); return nodes,edges
        if min(dist.values())<-60: break
    cur=min(dist,key=dist.get); seen={}; path=[]
    while cur not in seen and cur in pred:
        seen[cur]=len(path); nd,w,lab=pred[cur]; path.append((nd,w,lab,cur)); cur=nd
    cyc=path[seen.get(cur,0):]
    print('NEGATIVE CYCLE weight',sum(x[1] for x in cyc),'passes',len(cyc))
    for nd,w,lab,nd2 in reversed(cyc): print('  ',nd,'--',lab,w,'-->',nd2)
    return nodes,edges
main()
