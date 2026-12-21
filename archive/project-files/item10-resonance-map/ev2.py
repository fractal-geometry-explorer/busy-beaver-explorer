"""Event-level emission map (cell coordinates; sweep start right after an emission: gadget 4 at cell 0, new runner at 5).
Rules (each found on the machine, checked against the real runs):
  runner: x(t) = x0 + 4(t-t0) + shift, shift += 2(2f-1) when it leaves a wall of form f (f=1 for a 5-wall)
  crossing: runner adjacent to a lone wall (x+3 = s) at t -> fused at t+1; the wall is active from tf=t+1 with P=P0+1,
            P(t) = Pa - 2(t-ta), form f(t) = fa + (t-ta) mod 2 (P0 = s for a 1-wall, s+2 for a 5-wall)
  merge:    runner adjacent to a resting runner at s -> 1-wall active from t+1 with P = s+1; then promotion at tm=t+1:
            frozen walls up to the next resting runner become active with P(tm)=P0; that runner moves from tm
  emission: when the first active wall reaches P = -3: T = ta + (Pa+3)/2; the row freezes as it is after T-1 cycles,
            and every cell moves +1 (the tape grew by one cell on the left)
  clusters: any other contact (runner meets a fused runner, touching runners, ...) is run on the machine (oracle) and
            its outcome is turned back into active walls, a runner, or a promotion.
"""
from cells import parts
from cyc import tape_of, cycle
class Unknown(Exception): pass
def canon(row):
    out=[]
    for s,b in row:
        if b==7: out+=[(s,5),(s+2,5)]
        elif b==9: out+=[(s,5),(s+2,5),(s+4,5)]
        else: out.append((s,b))
    return out
def key(row):
    return sorted(((s+2,'w') if b==5 else (s,'w') if b==1 else (s,str(b))) for s,b in canon(row))
ORC={}
G=40
def oracle(cl):
    """cl: tuple of (relcell, block) touching chain starting at 0. A runner arrives adjacent at time 0."""
    if cl in ORC: return ORC[cl]
    D=('D',1)
    bl=[4]+[D]*G+[2]; c0=5+4*G+3
    pos=c0
    for s,b in cl:
        while pos<s: bl.append(D); pos+=4   # (cluster is touching: no gaps)
        bl.append(b); pos+=b+1
    cend=pos
    bl+= [D]*G+[2]+[D]*G+[1]
    far=cend+4*G
    t,p0=tape_of(bl,40); p=p0+1
    snaps=[]
    for tau in range(1,4*G):
        r,n,p=cycle(t,p)
        if not isinstance(r,list): raise Unknown('oracle_'+str(r))
        ps=parts(t,p-1)
        if ps[0]!=(0,4): raise Unknown('oracle_gadget')
        farmoved = (far,2) not in ps
        loc=[(s-c0,b) for s,b in ps[1:] if s<far-1] if not farmoved else [(s-c0,b) for s,b in ps[1:] if s<cend+8]
        snaps.append(loc)
        if farmoved:
            res=('promote',tau-1,snaps[:-1])   # promotion at tm=tau-1; snapshot list up to tm
            ORC[cl]=res; return res
        if loc and loc[-1][1]==2 and loc[-1][0]>=cend-c0 and (len(loc)==1 or loc[-2][0]+loc[-2][1]+1<loc[-1][0]):
            res=('runner',tau,snaps); ORC[cl]=res; return res
    raise Unknown('oracle_timeout')
GORC={}
def gadget_oracle(ws):
    """ws: tuple of (P,f) active walls at time t* (= T-6 for the first), cells relative to the gadget.  Returns
    (delay d: emission at T*+d where T* = t*+6, list of (cell,block) near the gadget after the emission, frame shift)."""
    if ws in GORC: return GORC[ws]
    D=('D',1)
    cells_=[0]*40+[1,1,1,1,0]  # gadget 4 at 40
    pos=5
    for P,f in ws:
        s=P-2*f
        if s<pos or (s-pos)%4: raise Unknown('gor_lattice')
        while pos<s: cells_+=[1,1,1,0]; pos+=4
        cells_+=([1]*5+[0]) if f else [1,0]; pos+= 6 if f else 2
    while pos%4!=pos%4 or pos< ws[-1][0]+60: cells_+=[1,1,1,0]; pos+=4
    rpos=pos; cells_+=[1,1,0]; pos+=3
    for i in range(30): cells_+=[1,1,1,0]; pos+=4
    mpos=pos; cells_+=[1,0]; pos+=2
    cells_+=[1,1,1,0]*5+[0]*60
    t=cells_; p=41
    for tau in range(1,200):
        r,n,p=cycle(t,p)
        if not isinstance(r,list): raise Unknown('gor_'+str(r))
        ps=parts(t,p-1)
        if tau>=2 and ps[0]==(0,4) and len(ps)>1 and ps[1]==(5,2):
            off=p-1-40
            mk=[q for q in ps if q[1]==1 and q[0]+off>mpos-8]
            shift=mk[-1][0]+off-mpos if mk else None
            # walls left of the sentinel runner
            near=[q for q in ps[2:] if q[0]+off < rpos-2]
            rr=[q for q in ps if q[1]==2 and abs(q[0]+off-rpos)<4*tau+8 and q[0]+off>rpos-4]
            if len(rr)!=1: raise Unknown('gor_runner')
            eff=(rr[0][0]+off-shift-rpos)
            if eff%4: raise Unknown('gor_eff')
            res=(tau-6,near,shift,eff//4-6); GORC[ws]=res; return res
    raise Unknown('gor_timeout')
def walls_of(loc):
    """particles of a snapshot -> list of (P,f) for walls; non-wall particles returned separately"""
    w=[];o=[]
    for s,b in canon(loc):
        if b==1: w.append((s,0))
        elif b==5: w.append((s+2,1))
        else: o.append((s,b))
    return w,o
def P_FIRST(act,ts):
    P,t,f=act[0]; return P-2*(ts-t)
def epoch(row):
    assert row[0]==(0,4) and row[1]==(5,2)
    frozen=canon(row[2:])
    act=[]
    st={'x0':5,'t0':0,'shift':0}
    fused=None
    pending=None      # (t_start, offset, snaps) cluster in progress for freeze lookups
    t=0; k=0
    gad=None
    def emis():
        nonlocal gad
        if gad is not None: return gad[0]
        if not act: return None
        if len(act)>1:
            Pa,ta,fa=act[0]; T0=ta+(Pa+3)//2
            Pb,tb,fb=act[1]
            if Pb-2*(T0-1-tb) < 7:
                raise Unknown('gadget_double')
                ts=T0-6
                if ts<1: raise Unknown('gadget_early')
                ws=tuple((P-2*(ts-tq),(fq+ts-tq)%2) for P,tq,fq in act if P-2*(ts-tq)<P_FIRST(act,ts)+40)
                for P,tq,fq in act:
                    if tq>ts: raise Unknown('gadget_young_wall')
                d,near,shift,de=gadget_oracle(ws)
                if shift is None: raise Unknown('gadget_shift')
                gad=(T0+de,near,shift,len(ws),T0+d)
                return gad[0]
        Pa,ta,fa=act[0]
        if (Pa+3)%2: raise Unknown('parity')
        return ta+(Pa+3)//2
    def touching(i):
        return frozen[i+1][0]==frozen[i][0]+frozen[i][1]+1 if i+1<len(frozen) else False
    def promote(tm):
        nonlocal k,fused
        while True:
            if k>=len(frozen): raise Unknown('last_runner_merged')
            s2,b2=frozen[k]
            if b2 in (1,5):
                f2=1 if b2==5 else 0; act.append((s2+2*f2,tm,f2)); k+=1; continue
            if touching(k) and frozen[k+1][1] not in (1,5): raise Unknown('promote_touch')
            if b2==2: k+=1; st.update(x0=s2,t0=tm,shift=0); return
            if b2 in (0,4): k+=1; st.update(x0=s2,t0=tm,shift=0); fused=(tm,s2-1,1 if b2==0 else 5); return
            raise Unknown('promote_%d'%b2)
    frozen_out=None
    while True:
        T=emis()
        if T is not None and t>=T-1: break
        x=st['x0']+4*(t-st['t0'])+st['shift']
        if fused is not None:
            tf,s,b=fused
            f=1 if b==5 else 0
            st['shift']+=2*(2*f-1); fused=None
            act.append((s+2*f+1,tf,f))
            while k<len(frozen) and frozen[k][1] in (1,5) and frozen[k][0]<s+b+1:
                s3,b3=frozen[k]; f3=1 if b3==5 else 0; st['shift']+=2*(2*f3-1); act.append((s3+2*f3+1,tf,f3)); k+=1
            t+=1
            x=st['x0']+4*(t-st['t0'])+st['shift']
            if k<len(frozen) and frozen[k][0]<x+3:
                s2,b2=frozen[k]
                if b2 in (1,5) and s2<x: fused=(t,s2,b2); k+=1
                else: raise Unknown('emerge_overlap_%d_%d'%(b2,x-s2))
            continue
        if k>=len(frozen): raise Unknown('no_particle_ahead')
        s,b=frozen[k]
        if x+3==s:
            lone = not touching(k)
            if b in (1,5) and (lone or frozen[k+1][1] in (1,5)):
                fused=(t+1,s,b); k+=1; t+=1; continue
            if b==2 and lone:
                act.append((s+1,t+1,0)); k+=1; promote(t+1); t+=1; continue
            # cluster: touching chain
            j=k; cl=[(0,b)]
            while touching(j): j+=1; cl.append((frozen[j][0]-s,frozen[j][1]))
            kind,tend,snaps=oracle(tuple(cl))
            T=emis()
            if T is not None and T-1<=t+tend:
                # freeze inside the cluster interval: take the snapshot
                tau=T-1-t
                loc=snaps[tau-1] if tau>=1 else [(-3,2)]+cl
                frozen_out=[(c+s,bb) for c,bb in loc]; k=j+1; break
            loc=snaps[tend-1] if kind=='runner' else (snaps[tend-1] if tend>=1 else [])
            w,o=walls_of(loc)
            for P,f in w: act.append((P+s,t+tend,f))
            k=j+1
            if kind=='runner':
                rx=[c for c,bb in o if bb==2]
                if len(o)!=1: raise Unknown('oracle_out')
                st.update(x0=rx[0]+s,t0=t+tend,shift=0)
                if k<len(frozen) and frozen[k][0]<rx[0]+s+3: raise Unknown('cluster_crowded')
                t=t+tend
            else:
                if o: raise Unknown('oracle_promote_out')
                promote(t+tend); t=t+tend
            act.sort(key=lambda a:a[0]+2*a[1])   # order by P at a common time
            continue
        if x+3>s: raise Unknown('overlap')
        dt=s-3-x
        if dt%4: raise Unknown('misaligned')
        tn=t+dt//4
        if T is not None and tn>=T-1: t=T-1; break
        t=tn
    tt=T-1
    out=[(0,4),(5,2)]
    sh=1; first=1
    if gad is not None:
        _,near,sh,nw,Tc=gad; out+=near; first=nw
    for Pa,ta,fa in act[first:]:
        P=Pa-2*(tt-ta); f=(fa+(tt-ta))%2
        out.append((P-2*f+sh,5 if f else 1))
    if frozen_out is not None:
        out+=[(c+sh,bb) for c,bb in frozen_out]
    else:
        x=st['x0']+4*(tt-st['t0'])+st['shift']
        if fused is not None:
            tf,s,b=fused
            if k<len(frozen) and frozen[k][1] in (1,5) and frozen[k][0]<s+b+1:
                out.append((x+sh,6)); k+=1      # fused with both walls of a 7
            else: out.append((x+sh,0 if b==1 else 4))
        else: out.append((x+sh,2))
    for s,b in frozen[k:]: out.append((s+sh,b))
    return sorted(out),(T if gad is None else gad[4])
