"""Jump simulator v2: exact run-length simulation + base-4 counter jumps; the right end may face a long run of
zeros followed by debris (after a reset), not only blank tape."""
import sys,time
from bsim import *
from levels import *
MINB=4; MARGIN=120
cells=lambda t: sum(len(WORD[k])*c for k,c in t)
def ckpt(s):
    """A moving left inside the 1^9 that ends the written tape; right of it only zeros (>=MARGIN) then anything.
    returns (L normalised, r, rest tokens after the ones, zeros count or None if blank)"""
    if s.st!=0 or s.d!=0 or not s.R: return None
    top=s.R[-1]
    if top[1]>2 or top[0][0]!='1': return None
    if len(s.R)>=2 and s.R[-2][0]!=Z and s.R[-2][1]>2 : return None
    l,r=dump(s)
    if not r or r[0][0]!='1' or not (4<=r[0][1]<=9): return None
    rr=r[0][1]
    if len(r)==1: z=None
    else:
        if r[1][0]!='0' or r[1][1]<MARGIN: return None
        z=r[1][1]
    L=show(l); tail=' a'+('' if rr==9 else ' 1' if rr==8 else f' 1^{9-rr}')
    if not L.endswith(tail): return None
    return L[:-len(tail)]+' a 1^2', rr, r[1:], z
def chain(L):
    sp=split(L)
    if sp is None: return None
    prefix,digs,blocks=sp
    k=len(digs); lo=k
    while lo>0 and blocks[lo-1]>=MINB: lo-=1
    if lo==k: return None
    pre=prefix
    for d,n in zip(digs[:lo],blocks[:lo]):
        pre+=' '+S[d]+(' u' if n==1 else f' u^{n}')
    return pre,digs[lo:],blocks[lo:]
def apply(ch,c):
    pre,dg,bl=ch; m=len(dg); nd=[0]*m; nb=list(bl); low=0
    for j in range(m-1,-1,-1):
        w=4**(m-1-j); a=(low+c)//w
        d=dg[j]; full,rem=divmod(a,4); inc=2*full
        for x in range(rem):
            if (d+x)%4 in (1,3): inc+=1
        nb[j]+=inc; nd[j]=(d+a)%4
        if j==0: assert d+a<=3
        low+=d*w
    return join(pre,nd,nb)
def cmax(ch):
    pre,dg,bl=ch; a=0
    for d in dg: a=a*4+(3-d)
    return a
def run(maxtrips,log,wall=1e9,start=None,hook=None):
    s=Sim(); trips=0; nj=0; t0=time.time(); nck=0
    if start: load(s,parse(start[0]),parse(start[1]),start[2],start[3])
    while trips<maxtrips and not s.halted and time.time()-t0<wall:
        s.step()
        c=ckpt(s)
        if not c: continue
        L,r,rest,z=c; nck+=1
        if hook: hook(s,L,r,rest,z,trips)
        ch=chain(L)
        if ch is None:
            log.write(f'ck {nck} trips~{trips} {L} > {show(rest)}\n'); continue
        cj=cmax(ch)
        base0=cells(parse(L[:-4]))
        if z is not None:
            room=z-MARGIN
            grow=lambda c: cells(parse(apply(ch,c)[:-4]))-base0
            if grow(cj)>room:
                lo_,hi_=0,cj
                while lo_<hi_:
                    mid=(lo_+hi_+1)//2
                    if grow(mid)<=room: lo_=mid
                    else: hi_=mid-1
                cj=lo_
        if cj<=0:
            log.write(f'ck {nck} trips~{trips} {L} > {show(rest)}\n'); continue
        newL=apply(ch,cj); trips+=cj; nj+=1
        phi=(base0+9-r)%6
        base=parse(newL[:-4]); l0=cells(base)
        r2=[x for x in range(4,10) if (l0+9-x)%6==phi][0]
        lt=base+([('1',9-r2)] if r2<9 else [])
        rt=[('1',r2)]
        if z is not None:
            # the head cell moved right by (l0+9-r2)-(base0+9-r) cells; ones end r2 cells right of it
            shift=(l0+9-r2)-(base0+9-r); nz=z-(shift+r2-r)
            assert nz>=MARGIN-12, (nz,z,shift)
            rt=[('1',r2),('0',nz)]+rest[1:]
        load(s,lt,rt,0,0)
        log.write(f'jump {nj} trips+{cj} total~{trips} {newL} > {show(rt[1:])}\n'); log.flush()
    if s.halted:
        l,r=dump(s); log.write(f'HALT state {"ABCDEF"[s.st]} {show(l)} > {show(r)}\n')
    return s,trips
if __name__=='__main__':
    run(float(sys.argv[1]),sys.stdout,float(sys.argv[2]) if len(sys.argv)>2 else 1e9)
