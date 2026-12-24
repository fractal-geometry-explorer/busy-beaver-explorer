import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from table import *
from units import parse
def ustr(u):
    k,j,sat=u
    s='111'+''.join('01'[i%2] for i in range(k))+'0'*j
    if sat: s+=''.join('10'[i%2] for i in range(sat))+'0000'
    return s
class GapClosed(Exception): pass
TH=12
def run_prefix(c, g, nvis, used=None, trace=None):
    """c[0] edge cluster (after an exit to the right), c[1..m] units, g[0..m-1] gaps. Head: just left the edge to the right.
    Yields the state after each later exit of the edge to the right."""
    m=len(c)-1; c=list(c); g=list(g)
    i=1; side='L'; ph=(2+g[0]-1)%4   # phase index at the first background cell after the edge is 2
    vis=0; steps=0
    while vis<nvis:
        lctx='blank' if i==0 else 'bg'
        key=(c[i],lctx,'bg',side,ph if side=='L' else None)
        if used is not None: used[key]=used.get(key,0)+1
        pieces,dlo,dhi,exs,exph,st,pex=collide(*key)
        if len(pieces)!=1: raise GapClosed("cluster vanished at %d"%i)
        c[i]=pieces[0]
        if i>0: g[i-1]+=dlo
        if i<m: g[i]-=dhi
        if i>0 and g[i-1]<TH: raise GapClosed("gap %d below %d"%(i-1,TH))
        if i<m and g[i]<TH: raise GapClosed("gap %d below %d"%(i,TH))
        if exs=='R':
            if i==0:
                vis+=1; yield tuple(c),tuple(g)
            if i==m: side='R'
            else: ph=(exph+g[i]-1)%4; i+=1; side='L'
        else:
            i-=1; side='R'
if __name__=="__main__":
    snap=sys.argv[1]; m=int(sys.argv[2]); start=float(sys.argv[3]); nv=int(sys.argv[4])
    rows=[]
    for line in open(snap):
        f=line.split()
        if int(f[0])<start: continue
        rows.append(parse(f[1:]))
        if len(rows)>nv: break
    U,G=rows[0]
    c=['11']+[ustr(u) for u in U[:m]]; g=[G[0]-1]+G[1:m]
    used={}; ok=0
    try:
        for k2,(cc,gg) in enumerate(run_prefix(c,g,2*nv,used)):
            if k2%2==0: continue
            k=k2//2
            U2,G2=rows[k+1]
            exp=(tuple(['11']+[ustr(u) for u in U2[:m]]), tuple([G2[0]-1]+G2[1:m]))
            if (cc,gg)!=exp:
                print("MISMATCH at visit",k+1); print(" sim ",cc,gg); print(" real",exp); break
            ok+=1
    except GapClosed as e: print("stopped:",e)
    print("m=%d: %d visits agree with the run; table entries used: %d"%(m,ok,len(used)))
