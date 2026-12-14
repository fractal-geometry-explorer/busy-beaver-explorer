"""Generic driver: event engine + period jumps.  E = eng1 (sea of 100) or eng2 (sea of 110).
After each exact event the state is reduced to a signature (walls, runs below SMALL exactly, the parity of the
others, the end word).  When the same signature comes back three periods in a row with the same run drift, the
same sweep count and a constant second difference of steps, the period is applied K times at once, with K such
that every falling run stays at least THRESH."""
import sys
sys.set_int_max_str_digits(0)
SMALL=64; THRESH=4096; H=200

class Run:
    def __init__(s, E, D, L, end, T, sw, jumps=True):
        s.E=E; s.D=list(D); s.L=L; s.end=end; s.T=T; s.sw=sw; s.jumps=jumps
        s.hist=[]; s.idx={}; s.events=0; s.pjumps=0; s.pjump_periods=0
        s.ovf_hook=None
    def sig(s):
        return (tuple((w, r if r<SMALL else -1-(r&1)) for w,r in s.D), s.L if s.L<SMALL else -1-(s.L&1), s.end)
    def vec(s):
        return [r for _,r in s.D]+[s.L]
    def step(s, target=None):
        """one plain jump (possibly empty) and one exact sweep. returns None or a STOP tuple."""
        E=s.E
        N=(E.next_bad(s.D,s.L) if E.NB2 else E.next_bad(s.D))-1
        if target is not None and s.sw+N>=target:
            N=target-s.sw
            if N>0:
                s.L,c=E.plain(s.D,s.L,N); s.T+=c; s.sw+=N
            return ('target',)
        if N>0:
            s.L,c=E.plain(s.D,s.L,N); s.T+=c; s.sw+=N
        s.pre=(list(s.D),s.L)
        r=E.exact(s.D,s.L,s.end)
        if r[0]!='ok': return r
        s.D=list(r[1][1]); s.L=r[1][2]; s.end=r[1][3]; s.T+=r[2]; s.sw+=1; s.events+=1
        if s.jumps: s.try_jump(target)
        return None
    def try_jump(s, target):
        sg=s.sig(); cur=len(s.hist)
        s.hist.append((sg, s.vec(), s.sw, s.T))
        lst=s.idx.setdefault(sg,[]); lst.append(cur)
        if len(lst)>=4:
            i3,i2,i1,i0=lst[-4:]
            P=i0-i1
            if i1-i2==P and i2-i3==P:
                e=[s.hist[k] for k in (i3,i2,i1,i0)]
                d=[[b-a for a,b in zip(e[t][1],e[t+1][1])] for t in range(3)]
                dsw=[e[t+1][2]-e[t][2] for t in range(3)]
                dT=[e[t+1][3]-e[t][3] for t in range(3)]
                if d[0]==d[1]==d[2] and dsw[0]==dsw[1]==dsw[2] and dT[2]-dT[1]==dT[1]-dT[0]:
                    dl=d[2]; dd=dT[2]-dT[1]
                    v=e[3][1]; K=None
                    for x,dx in zip(v,dl):
                        if dx<0:
                            k=(x-SMALL-4*(-dx))//(-dx)
                            K=k if K is None else min(K,k)
                    if K is None: K=10**6   # nothing falls: a cycle that would run forever?  cap it, keep going
                    if target is not None: K=min(K,(target-s.sw)//dsw[2]-1)
                    if K>=2:
                        nv=[x+K*dx for x,dx in zip(v,dl)]
                        s.D=[(w,nv[t]) for t,(w,_) in enumerate(s.D)]; s.L=nv[-1]
                        s.sw+=K*dsw[2]; s.T+=K*dT[2]+dd*K*(K+1)//2
                        s.pjumps+=1; s.pjump_periods+=K
                        s.hist=[]; s.idx={}
                        return
        if len(s.hist)>4*H:
            s.hist=s.hist[-H:]
            s.idx={}
            for k,h in enumerate(s.hist): s.idx.setdefault(h[0],[]).append(k)
