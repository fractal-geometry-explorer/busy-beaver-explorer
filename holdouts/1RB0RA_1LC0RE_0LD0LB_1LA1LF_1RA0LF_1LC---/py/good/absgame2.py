import os
import sys, itertools, time
from absgame import *
import absgame
K=int(sys.argv[2]) if len(sys.argv)>2 else 1
absgame.T=T=int(sys.argv[3]) if len(sys.argv)>3 else 8
SH=int(sys.argv[4]) if len(sys.argv)>4 else 3
NOFRESH=int(sys.argv[5]) if len(sys.argv)>5 else 1
ANYREM=int(sys.argv[6]) if len(sys.argv)>6 else 0
DEEP=int(sys.argv[7]) if len(sys.argv)>7 else 0
MAXW=6
EXACT=int(sys.argv[10]) if len(sys.argv)>10 else 0
POSMODE=int(sys.argv[8]) if len(sys.argv)>8 else 0
POSSTATES=[int(c) for c in (sys.argv[9] if len(sys.argv)>9 else '012345')]

def eat_options(key):
    if EXACT:
        ks=key[1]
        if ks[0]==('L',1,2) and ks[-1][0]=='W' and len(ks)==2:
            yield ('RETKEY',(ks[0],(0,7),(0,1),('W',0,0)))
        return
    yield from eat_options0(key)
def eat_options0(key):
    """key = ('EXIT', ks): replace the wall by remnant + up to K short runs + new wall (any residue)."""
    ks=key[1]; assert ks[-1][0]=='W'
    pre=list(ks[:-1]); wb=ks[-1][1]
    for l in (range(1,T) if ANYREM else (T-2,T-1)):
        for m in range(0,K+1):
            for lens in itertools.product(range(1,SH+1),repeat=m):
                for res in range(4):
                    seq=[l]+list(lens)
                    runs=[]; b=wb
                    for n in seq:
                        runs.append((b,n)); b=b^((n-1)&1)
                    runs.append(('W',b,res))
                    yield ('RETKEY', tuple(pre+runs))

def main():
    ntrip=int(sys.argv[1])
    s=Sim(); s.st=3; t=0
    while True:
        if s.at_left():
            t+=1
            if t==ntrip: break
        s.step()
    k0=key_of(bruns(s),'TRIP')+(False,); print(k0)
    from collections import deque
    edges=[]; dq=deque([k0]); seen={k0}; bad=[]
    t0=time.time()
    while dq:
        k=dq.popleft()
        fresh=k[2]; kk=(k[0],k[1])
        if k[0]=='TRIP': outs=[(seg_abs(kk,'TRIP'),0)]; fresh=False
        elif k[0]=='EXIT':
            outs=[(seg_abs(kk,'RET'),0)]
            if (len(k[1])==2 or (DEEP and len(k[1])<=MAXW-3)) and (not fresh or not NOFRESH):
                for e in eat_options(kk):
                    outs.append((('EAT',e+(True,)),0))
        else:  # RETKEY: content chosen, head returns by sweep of new wall
            if POSMODE:
                ks=k[1]; nshort=sum(1 for x in ks[1:-1] if isinstance(x[0],int)); 
                tot=sum(x[1] for x in ks[1:-1])
                lastrem=ks[1][1]
                outs=[(seg_abs(('R',ks),('POS',p,st)),0) for p in range(lastrem-2,tot+3) for st in POSSTATES]
            else:
                outs=[(seg_abs(('R',k[1]),'RET'),0)]
        for o,_ in outs:
            if o[0]=='EAT':
                v=o[1]; edges.append((k,v,0))
                if v not in seen: seen.add(v); dq.append(v)
            elif o[0] in ('TRIP','EXIT'):
                v=o[1]+(fresh if o[0]=='EXIT' else False,)
                edges.append((k,v,o[2]))
                if v not in seen: seen.add(v); dq.append(v)
            elif o[0] in ('BAD','LOOP','INCONSISTENT'):
                bad.append((o,k))
        if len(seen)>200000: print('too many'); break
    print(len(seen),'states',len(edges),'edges',len(bad),'bad/loop/incons', '%.0fs'%(time.time()-t0))
    for b in bad[:10]: print('  ',b)
    # Bellman-Ford for negative cycles
    nodes=list(seen); idx={n:i for i,n in enumerate(nodes)}
    E=[(idx[u],idx[v],w) for u,v,w in edges]
    d=[0]*len(nodes); pred=[-1]*len(nodes)
    for it in range(len(nodes)+1):
        ch=-1
        for u,v,w in E:
            if d[u]+w<d[v]: d[v]=d[u]+w; pred[v]=u; ch=v
        if ch<0: break
    if ch<0:
        print('NO negative cycle; min potential',min(d))
    else:
        x=ch
        for _ in range(len(nodes)): x=pred[x]
        cyc=[x]; y=pred[x]
        while y!=x: cyc.append(y); y=pred[y]
        print('NEGATIVE cycle, length',len(cyc))
        for c in reversed(cyc[-30:]): print('   ',nodes[c])
main()
