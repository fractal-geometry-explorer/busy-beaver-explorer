"""Closure of the old-tape reader coupled with the near groups (lean/OldRead.lean).

A state is (near groups w, old-tape bits ph not yet aligned with a group, generator state of the old-tape language).
The groups are w ++ (deep part in Dset2) ++ (far part); the old tape is ph followed by converted groups of Dset2,
digits at least GAP W's apart except in the clusters PATS, then blanks.  Every pass type allowed by w is scanned for
every continuation of the old tape; the near groups kept are the nearest one and all up to the last one outside Dset2.

usage: python3 old_read.py "2.1,2.2,2.3,2.5,3.4,3.5,3.7,4.3,3.3,2.4,3.6" 1 12 "01010100010" 4 end
  -> states 221, no problems.  old_read_emit.py writes the list RS of lean/OldRead.lean.
"""
import sys
sys.setrecursionlimit(10000)
def cvw(p,q):
    z=lambda k:[0,1,0,0,1,0]*k
    if q%3==0: return [0,1]*p+z(q//3)
    return [0,1]*p+[0]+z(q//3)+[0,1,0]
D2=[(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3),(3,3),(2,4),(3,6)]
D2s=set(D2)
def isPass(g): p,q=g; return p>=1 and q>=2 and q%3!=1
def Rs(g):
    p,q=g
    return [(2,1)]*(q//3-1)+[(2,p+1)] if q%3==0 else [(2,1)]*(q//3)+[(2,p)]
def MRs(g,P):
    p,q=g
    return [(2,1)]*(q//3-1)+[(P,p+3)] if q%3==0 else [(2,1)]*(q//3)+[(P,p+2)]
def turn(rest):
    p,q=rest[0]
    if p>=2 and q==1: return ('E',p+1,rest[1:])
    if p>=2 and q>=4 and q%3==1: return ('C',[(2,1)]*((q-4)//3)+[(p+1,3)]+rest[1:])
    return None
ALPHA=[tuple(map(int,a.split('.'))) for a in sys.argv[1].split(',')]
M=int(sys.argv[2]); MAXW=int(sys.argv[3]) if len(sys.argv)>3 else 8
problems=[]
GAP=int(sys.argv[5]) if len(sys.argv)>5 else 0
GEN=[0]
ENDOK=len(sys.argv)>6 and sys.argv[6]=='end'
PATS=[((3,4),0,(2,3)),((2,3),0,(2,3)),((2,3),0,(2,3),1,(3,4)),((2,3),0,(2,3),1,(2,1)),((2,3),3,(2,3),0,(2,3),1,(2,1))]
PREF=set(p[:k] for p in PATS for k in range(1,len(p)+1))
def need(buf,k):
    if len(buf)>=k: yield buf; return
    g0=GEN[0]
    if g0==-1: yield buf+[0]*(k-len(buf)+4); return
    ws,cl=g0
    if ENDOK and ws>=GAP:
        GEN[0]=-1; yield from need(buf,k); GEN[0]=g0
    for g in ALPHA:
        if g==(2,2): GEN[0]=(min(GAP,ws+1),cl if ws+1<GAP else ())
        elif ws>=GAP: GEN[0]=(0,(g,))
        else:
            c2=cl+(ws,g)
            if c2 not in PREF: continue
            GEN[0]=(0,c2)
        yield from need(buf+cvw(*g),k)
        GEN[0]=g0
def scan(p,q,acc,buf,depth=0):
    if depth>60: problems.append(('longscan',p,q)); return
    for b in need(buf,4):
        t=b[:4]; rest=b[4:]
        if t[0]==1 and t[1]==0: yield from scan(p,q+1,acc,b[2:],depth+1); continue
        if t==[0,1,0,0]:
            yield from (scan(p+2,0,acc,rest,depth+1) if q==0 else scan(2,0,[(p,q)]+acc,rest,depth+1)); continue
        if t==[0,0,1,0]:
            if q==0: yield from scan(p+2,0,acc,rest,depth+1)
            elif q==1: yield from scan(p+3,0,acc,rest,depth+1)
            else: yield from scan(3,0,[(p,q-1)]+acc,rest,depth+1)
            continue
        if t==[0,1,0,1]:
            yield (acc,tuple([0,1]*p+[0]+rest)) if q==0 else ([(p,q)]+acc,tuple([0]+rest)); continue
        if GEN[0]==-1 and not any(b):
            yield (acc,tuple([0,1]*p)) if q==0 else ([(p,q)]+acc,()); continue
        problems.append(('stuck',p,q,tuple(b[:8])))
def outcomes(w):
    """(type, P, near) where the new groups are N ++ near ++ (D2 deep) ++ far"""
    if any(not isPass(g) for g in w):
        i=next(i for i,g in enumerate(w) if not isPass(g)); pre=w[:i]; t=turn(w[i:])
        if t is None: problems.append(('noturn',tuple(w))); return []
        if t[0]=='C': return [('C',0,sum(map(Rs,pre),[])+t[1])]
        if not pre: return [('E',t[1],t[2])]
        return [('C',0,sum(map(Rs,pre[:-1]),[])+MRs(pre[-1],t[1])+t[2])]
    R=sum(map(Rs,w),[])
    if not w: return [('C',0,[]),('E',3,[])]
    return [('C',0,R),('C',0,sum(map(Rs,w[:-1]),[])+MRs(w[-1],3))]
def canon(gs):
    k=min(M,len(gs))
    while any(g not in D2s for g in gs[k:]): k+=1
    return tuple(gs[:k])
def step(st):
    w,ph,gen=st; res=[]
    if gen==-1: ph=tuple(ph)+(0,)*8
    for ty,P,near in outcomes(list(w)):
        GEN[0]=gen
        for b in need(list(ph),1):
            if b[0]!=0: problems.append(('head1',st,ty)); continue
            for N,ph2 in scan(2 if ty=='C' else P, 0 if ty=='C' else 2, [], b[1:]):
                gen2=GEN[0]
                w2=canon(N+near)
                if len(w2)>MAXW or len(ph2)>40: problems.append(('big',w2,len(ph2))); continue
                if gen2==-1:
                    ph2=list(ph2)
                    while ph2 and ph2[-1]==0: ph2.pop()
                    ph2=tuple(ph2)
                res.append(((w2,ph2,gen2),ty,tuple(N)))
    return res
if __name__=='__main__':
    init=[(tuple(),tuple(map(int,s)),(GAP,())) for s in sys.argv[4].split(',')] if len(sys.argv)>4 else [((),(0,1,0,1,0,1,0))]
    seen=set(init); todo=list(init); edges=0
    while todo and len(seen)<20000:
        st=todo.pop()
        for s2,ty,N in step(st):
            edges+=1
            if s2 not in seen: seen.add(s2); todo.append(s2)
    print('states',len(seen),'edges',edges,'problems',len(problems))
    import collections; print(collections.Counter(p[0] for p in problems)); print(problems[:6])
    print('windows',len(set(w for w,_,_ in seen)),sorted(set(w for w,_,_ in seen),key=len)[-5:])
