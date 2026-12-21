"""post* with the wall = blank tape (head may stand on W, read 0, W stays below)."""
import sys, os
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/pdsexit')
import pds
from collections import defaultdict

def poststar_blank(m, k, q0, d0s, far=None):
    far = far or pds.Far(k)
    halts=set(); rc={}
    def rules(p,g):
        if (p,g) in rc: return rc[(p,g)]
        _,d,q=p; out=[]
        bit = '0' if g=='W' else g
        r=m.rules.get((q,bit))
        if r is None:
            halts.add((d,q,g))
        else:
            w,mv,q2=r
            if mv=='L':
                out.append((('c',far.push(d,w),q2), ('W',) if g=='W' else ()))
            else:
                for d1,a in far.pop(d):
                    out.append((('c',d1,q2),(a,w,'W') if g=='W' else (a,w)))
        rc[(p,g)]=out; return out
    rel=set(); relfrom=defaultdict(list); epsinto=defaultdict(list); work=[]
    for d0 in d0s: work.append((('c',d0,q0),'W','F'))
    def addrel(t):
        rel.add(t); relfrom[t[0]].append((t[1],t[2]))
    cnt=0
    while work:
        t=work.pop()
        if t in rel: continue
        addrel(t); p,g,q=t
        if p[0]!='c':
            for pp in epsinto.get(p,[]): work.append((pp,g,q))
            continue
        if g is not None:
            for (p2,w) in rules(p,g):
                if len(w)==0: work.append((p2,None,q))
                elif len(w)==1: work.append((p2,w[0],q))
                else:
                    # chain of intermediate nodes
                    prev=p2
                    for i,s in enumerate(w[:-1]):
                        mid=('m',p2,w[i:])
                        work.append((prev,s,mid)) if i==0 else None
                        if i>0:
                            tt=(prev,s,mid)
                            if tt not in rel:
                                addrel(tt)
                                for pp in epsinto.get(prev,[]): work.append((pp,s,mid))
                        prev=mid
                    tt=(prev,w[-1],q)
                    if tt not in rel:
                        addrel(tt)
                        for pp in epsinto.get(prev,[]): work.append((pp,w[-1],q))
        else:
            if p not in epsinto[q]: epsinto[q].append(p)
            for (g2,q2) in list(relfrom.get(q,[])): work.append((p,g2,q2))
    return rel,halts

if __name__=='__main__':
    tm=sys.argv[1]; k=int(sys.argv[2]); side=sys.argv[3] if len(sys.argv)>3 else 'R'
    m=pds.Machine(tm)
    if side=='R': m=m.mirror()
    rel,halts=poststar_blank(m,k,'A',['0'*k])
    print('K',k,'rel',len(rel),'halts',len(halts), sorted(halts)[:10])
