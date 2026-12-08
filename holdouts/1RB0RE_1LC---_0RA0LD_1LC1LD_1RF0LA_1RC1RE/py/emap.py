"""Exact emission map of the table 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE (README, "Exact emission map").

usage (from the repo root):
  gcc -O2 -o /tmp/emap_dump holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/py/emap_dump.c
  /tmp/emap_dump START STEPS [EVERY] > rows.txt     START 0 = A (this machine), 5 = F (twin), 3 = D (mirror)
  python3 holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/py/emap.py check rows.txt [pairs]
`check` applies the map to each emission row of the dump and compares the result with the next emission row
(`pairs`: the dump was written with EVERY > 1, so compare lines 1-2, 3-4, ...).  It prints how many transitions
the map reproduces exactly, how many differ (none so far) and which situations it does not cover yet.

Event-level emission map (cell coordinates; sweep start right after an emission: gadget 4 at cell 0, new runner at 5).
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
W=[[1,0],[1,-1],[0,0],[1,1],[1,0],[1,1]]
M=[[1,1],[-1,0],[1,-1],[-1,-1],[1,-1],[1,1]]
NX=[[1,4],[2,-1],[0,3],[2,3],[5,0],[2,4]]
def tape_of(blocks,pad=40):
    t=[0]*pad
    for b in blocks:
        if isinstance(b,tuple): t+= [1,1,1,0]*b[1]
        else: t+=[1]*b+[0]
    return t+[0]*pad, pad
def blocks_of(t,start):
    out=[];k=0;i=start
    last=max(i for i,c in enumerate(t) if c) if any(t) else start
    while i<=last+1:
        if t[i]: k+=1
        else: out.append(k);k=0
        i+=1
    return out
def comp(bl):
    out=[];run=0
    for b in bl:
        if b==3: run+=1
        else:
            if run: out.append(('D',run));run=0
            out.append(b)
    if run: out.append(('D',run))
    return out
def fmt(bl):
    s=''
    for b in comp(bl):
        if isinstance(b,tuple): s+='.' if b[1]==1 else '(%d)'%b[1]
        else: s+=str(b) if b<10 else '[%d]'%b
    return s
def cycle(t,p,lim=10**7):
    """from sweep start (state F at p, cell p-1 =1 first cell of gadget, all left blank) run to next sweep start"""
    s=5;n=0;lo=p-1
    while True:
        x=t[p];nx=NX[s][x]
        if nx<0: return None,n,p
        t[p]=W[s][x];p+=M[s][x];s=nx;n+=1
        if p<1 or p>=len(t)-1: return 'edge',n,p
        lo=min(lo,p)
        if s==5 and t[p-1]==1 and not any(t[lo-1:p-1]): return t,n,p
        if n>lim: return 'lim',n,p

def parts(t,start):
    out=[];i=start;k=0;s=start
    last=max(i for i,c in enumerate(t) if c)
    while i<=last+1:
        if t[i]: k+=1
        else:
            if k!=3: out.append((s-start,k))
            k=0; s=i+1
        i+=1
    return out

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
def walls_of(loc):
    """particles of a snapshot -> list of (P,f) for walls; non-wall particles returned separately"""
    w=[];o=[]
    for s,b in canon(loc):
        if b==1: w.append((s,0))
        elif b==5: w.append((s+2,1))
        else: o.append((s,b))
    return w,o
def epoch(row):
    assert row[0]==(0,4) and row[1]==(5,2)
    frozen=canon(row[2:])
    act=[]
    st={'x0':5,'t0':0,'shift':0}
    fused=None
    pending=None      # (t_start, offset, snaps) cluster in progress for freeze lookups
    t=0; k=0
    def emis():
        if not act: return None
        if len(act)>1:
            Pa,ta,fa=act[0]; T0=ta+(Pa+3)//2
            Pb,tb,fb=act[1]
            if Pb-2*(T0-1-tb) < 7:
                # a second wall reaches the gadget while it is absorbing the first (emission delayed): not covered yet
                raise Unknown('gadget_double')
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
    return sorted(out),T


def rows(fn):
    for line in open(fn):
        if not line.startswith("E "):
            continue
        a, b = line.split(" : ", 1)
        yield int(a.split()[1]), [tuple(map(int, x.split(":"))) for x in b.split("|")[0].split()]


def check(fn, pairs=False):
    from collections import Counter
    R = list(rows(fn))
    c = Counter()
    for k in range(0, len(R) - 1, 2 if pairs else 1):
        (cy, row), (cy2, nrow) = R[k], R[k + 1]
        try:
            pr, T = epoch(row)
        except Unknown as e:
            c["not covered: " + str(e)] += 1
            continue
        if T != cy2 - cy:
            c["MISMATCH (time)"] += 1
            continue
        lim = min(pr[-1][0], nrow[-1][0]) - 20
        a = [p for p in key(pr) if p[0] < lim]
        b = [p for p in key(nrow) if p[0] < lim]
        c["exact" if a == b else "MISMATCH"] += 1
    for k, v in sorted(c.items(), key=lambda x: -x[1]):
        print("%-40s %d" % (k, v))


if __name__ == "__main__":
    import sys
    if len(sys.argv) >= 3 and sys.argv[1] == "check":
        check(sys.argv[2], len(sys.argv) > 3 and sys.argv[3] == "pairs")
    else:
        print(__doc__)
