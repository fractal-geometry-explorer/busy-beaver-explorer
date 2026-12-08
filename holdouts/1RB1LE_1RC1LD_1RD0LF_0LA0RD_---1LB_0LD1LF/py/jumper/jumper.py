"""Exact (tape) accelerated run of T by jumping both counters; steps from a per-stretch additive cost model fitted
exactly on directly simulated events."""
import sys, re, numpy as np, json, time, os
DEBUG=os.environ.get('DEBUG')
VALIDATE=int(os.environ.get('VALIDATE','0'))
from jump import *

def dend(d): return d[1]+(4 if d[0]=='w' else 1)
def dkeys(digits):
    return [(d[0], 'g' if i==0 or dend(digits[i-1])!=d[1] else '') for i,d in enumerate(digits)]
def keyset(digits):
    ks=[]
    for t,g in sorted(set(dkeys(digits))):
        for v in range(4 if t=='w' else 2): ks.append((t,g,v))
    return ks
def zfeat(digits,z0,z1):
    f={}; sh=0; dk=dkeys(digits)
    for i,d in enumerate(digits):
        nb=dbits(d); v0=(z0>>sh)&((1<<nb)-1); v1=(z1>>sh)&((1<<nb)-1)
        if v0!=v1: k=dk[i]+(v0,); f[k]=f.get(k,0)+1
        sh+=nb
    return f
from costfit import tones
from lib import rle

def epoch_start_from_end(o):
    # o: seg output tuple for END: kind steps state head org tape; head at left end in F
    h=int(o[3]); org=int(o[4]); tp=o[5]
    s=tp[h-org:] if h>=org else '0'*(org-h)+tp
    # s[0] is the head cell (0)
    n=len(re.match('1*',s[1:]).group())
    return n, s

def sum_tones(i,N):
    tot=0; j=1
    while (1<<j)<=i+N+1:
        P=1<<j; r=P-1
        cnt=lambda x: (x - r + P)//P if x>=r else 0   # count k in [0,x) ... use floor
        def c(x):  # number of k in [0,x) with k%P==r
            return (x + P - 1 - r)//P if x>0 else 0
        tot+=c(i+N)-c(i); j+=1
    return tot

def ztrans_counts(digits,z,N):
    KEYS=keyset(digits); dk=dkeys(digits)
    cnt={k:0 for k in KEYS}; sh=0
    for i,d in enumerate(digits):
        nb=dbits(d); W=1<<sh; b=1<<nb
        c=(z+N)//W - z//W
        v=(z>>sh)&(b-1)
        full,rem=divmod(c,b)
        for u in range(b): cnt[dk[i]+(u,)]+=full
        for u in range(rem): cnt[dk[i]+((v+u)%b,)]+=1
        sh+=nb
    return cnt

def writeL(X,m,L):
    for j in range(m):
        bit=(L>>(m-1-j))&1
        X=X.setc(1+3*j,'111' if bit else '000')
    return X
def readL(X,m):
    if m<=0: return 0
    digs=[X.seg(1+3*j,3) for j in range(m)]
    if not all(d in('000','111') for d in digs): return None
    return int(''.join('1' if d=='111' else '0' for d in digs),2)


def redetect(X,h,q,B0,n,span=(-12,40)):
    """from config (X,h,q) find a new event cell B with alternating D/F arrivals and an exact cost fit.
    returns (steps to first D event at B, B, Cfg) or None"""
    cands=sorted(range(B0+span[0],B0+span[1]),key=lambda b:(abs(b-B0),b))
    for Bp in cands:
        o=seg(X.tape,X.org,h,q,Bp,40,quiet=0)
        evs=[(int(o[a+1]),o[a+2],a) for a in range(0,len(o),6) if o[a]=='EV']
        ks=''.join(e[1] for e in evs)
        if len(ks)<40: continue
        tail=ks[4:]
        if not (set(tail[0::2])=={'D'} and set(tail[1::2])=={'F'} or set(tail[1::2])=={'D'} and set(tail[0::2])=={'F'}): continue
        De=[e for e in evs[4:] if e[1]=='D']
        e=De[0]
        Y=Cfg(o[e[2]+5],int(o[e[2]+4]))
        Cs=[Cfg(o[d[2]+5],int(o[d[2]+4])) for d in De]
        mm=detect_m(Cs)
        if mm is None: continue
        if any(readL(Cs[k+1],mm)!=readL(Cs[k],mm)+1 for k in range(len(Cs)-1)): continue
        digits,why=probe(Y,Bp,1+3*mm)
        if not digits or readz(Y,digits) is None: continue
        z0=readz(Y,digits)
        if any(readz(Cs[k],digits)!=z0+k for k in range(len(Cs))): continue
        run.boff=Bp-(n+5)
        return e[0],Bp,Y
    return None


def detect_m(Cs,jmax=600):
    """L's LSB digit: the 3-cell digit at 1+3j that toggles 000<->111 at every D event"""
    for j in range(jmax):
        v=[c.seg(1+3*j,3) for c in Cs]
        if all(x in('000','111') for x in v) and all(v[k]!=v[k+1] for k in range(len(v)-1)): return j+1
    return None
def same_outside(a,b,skip):
    lo=min(a.org,b.org); hi=max(a.org+len(a.tape),b.org+len(b.tape))
    return all(a.get(c)==b.get(c) for c in range(lo,hi) if c not in skip)

def measured_jump(Xb,B,m,digits,iL,zz,N,log=None,nrand=24):
    """exact step total for N counts from a D-event config with L=iL, Z=zz, by measuring the cost of every
    (L trailing-ones, Z carry depth, final digit value) case on constructed configs and checking additivity."""
    import random
    def cost(Lv,zv):
        Y=writeL(Xb,m,Lv); Y,ov=writez(Y,digits,zv); assert ov==0
        r=count(Y,B,maxsteps=10**8)
        if r[0] is None: return None
        Z1=writeL(Y,m,Lv+1); Z1,_=writez(Z1,digits,zv+1)
        if not same_outside(r[0],Z1,set()): return None
        return r[1]
    capbits=sum(map(dbits,digits))
    T00=cost(0,0)
    if T00 is None: return None,'T00'
    Tl={0:T00}
    for k in range(1,m):
        v=cost((1<<k)-1,0)
        if v is None: return None,f'Tl{k}'
        Tl[k]=v
    Tz={}; sh=0
    for i,d in enumerate(digits):
        nb=dbits(d)
        for v in range((1<<nb)-1):
            if i==len(digits)-1 and False: pass
            zv=(v<<sh)|((1<<sh)-1)
            c=cost(0,zv)
            if c is None: return None,f'Tz{i},{v}'
            Tz[(i,v)]=c
        sh+=nb
    # additivity check on random cases (plus the real neighbourhood)
    rnd=random.Random(iL^zz)
    tests=[(iL,zz),(iL+N-1,zz+N-1)]+[(rnd.randrange(0,(1<<m)-1),rnd.randrange(0,(1<<capbits)-1)) for _ in range(nrand)]
    for Lv,zv in tests:
        k=tones(Lv); sh=0
        for i,d in enumerate(digits):
            nb=dbits(d); v=(zv>>sh)&((1<<nb)-1)
            if v!=(1<<nb)-1: break
            sh+=nb
        pred=Tl[k]+Tz[(i,v)]-T00
        c=cost(Lv,zv)
        if c!=pred: return None,f'additivity L={Lv} z={zv} pred={pred} got={c}'
    tot=-T00*N
    for k,v in Tl.items():
        P=1<<(k+1); r=(1<<k)-1
        cnt=(iL+N-1-r)//P - (iL-1-r)//P
        tot+=v*cnt
    sh=0
    for i,d in enumerate(digits):
        nb=dbits(d)
        for v in range((1<<nb)-1):
            P=1<<(sh+nb); r=(v<<sh)|((1<<sh)-1)
            cnt=(zz+N-1-r)//P - (zz-1-r)//P
            tot+=Tz[(i,v)]*cnt
        sh+=nb
    return tot,'ok'

def describe(X,m,digits,B):
    """L width | mid (rle) | Z layout (w/b with gap contents) | right part (rle)"""
    if not digits: return f'L{m} | ? '
    z0=digits[0][1]
    mid=rle(''.join(X.get(c) for c in range(1+3*m,z0)))
    lay=[]; p=z0
    for d in digits:
        if d[1]>p: lay.append('['+''.join(X.get(c) for c in range(p,d[1]))+']')
        lay.append(d[0]); p=dend(d)
    hi=X.org+len(X.tape)
    right=rle(''.join(X.get(c) for c in range(p,hi)))
    return f"L{m} B={B} | mid {mid} | Z {''.join(lay)} | right {right}"

def run(start_tape, t0, tmax, log, K=4001):
    n,s=start_tape
    t=t0; nep=0
    while t<tmax:
        B=n+5+getattr(run,'boff',0); m=(n-1)//3-2
        if NEARCNT: log(f"NEAR {sorted(NEARCNT.items())}")
        for c in CTX: log(c)
        CTX.clear()
        log(f"EPOCH {t} n={n} R={rle(s[1+n:])[:160]}"); run.warned=False
        if getattr(run,'on_epoch',None): run.on_epoch(n,s,t)
        elif os.environ.get('EPOCHSTARTS'): open(os.environ['EPOCHSTARTS'],'a').write(json.dumps(dict(t=t,n=n,s=s))+'\n')
        nep+=1
        tstart=t
        o=seg(s,0,0,'F',B,1,near=True)
        if o[0]=='HALT': log(f"HALT {t+int(o[1])}"); return
        if o[0]=='END': t+=int(o[1]); n,s=epoch_start_from_end(o); continue
        t+=int(o[1])
        k=0
        while o[0]=='EV' and o[2]!='D' and k<6:
            o=seg(o[5],int(o[4]),int(o[3]),o[2],B,1); t+=int(o[1]); k+=1
        if o[0]!='EV' or o[2]!='D' or getattr(run,'boff',0)!=0:
            # re-find the engine from the epoch start, nearest to the nominal n+5
            run.boff=0
            r=redetect(Cfg(s,0),0,'F',n+5,n,span=(-20,40))
            if r is None:
                log(f'EPOCH-START no D near B={n+5}: {o[:4]}'); return
            t=tstart+r[0]; B=r[1]; X=r[2]
            log(f'NEWB-EPOCH n={n} B={B} (n+5{B-n-5:+d})')
        else:
            X=Cfg(o[5],int(o[4]))
        while True:   # D events of this epoch
            i=readL(X,m)
            # direct chunk + fit
            o=seg(X.tape,X.org,B,'D',B,K,quiet=0,near=True)
            evs=[]; endo=None
            for a in range(0,len(o),6):
                if o[a]=='EV': evs.append((int(o[a+1]),o[a+2],a))
                else: endo=o[a:a+6]
            if endo is not None:
                if endo[0]=='HALT': log(f"HALT {t+int(endo[1])}"); return
                if endo[0]=='END': t+=int(endo[1]); n,s=epoch_start_from_end(endo); break
            D=[e for e in evs if e[1]=='D']
            if not D:
                last=o[evs[-1][2]:evs[-1][2]+6] if evs else endo
                t+=int(last[1])
                r=redetect(Cfg(last[5],int(last[4])),int(last[3]),last[2],B,n)
                if r is None:
                    log(f'NOD at t={t} n={n} kinds={[e[1] for e in evs][:10]}'); return
                dt,B,X=r
                t+=dt
                log(f'NEWB t={t} n={n} B={B} (n+5{B-n-5:+d})')
                continue
            Ds=[(e[0],Cfg(o[e[2]+5],int(o[e[2]+4]))) for e in D]
            mm=detect_m([d[1] for d in Ds[:9]])
            if mm!=m:
                log(f'LSB t={t+Ds[0][0]} n={n} m={m}->{mm} (n-1)//3-2={(n-1)//3-2}')
                m=mm
            if m is None:
                t+=Ds[-1][0]; X=Ds[-1][1]; m=(n-1)//3-2; continue
            # fit
            Y0=Cfg(Ds[0][1].tape,Ds[0][1].org)
            digits,why=probe(Y0,B,1+3*m)
            z0=readz(Y0,digits)
            jumped=False
            if DEBUG: log(f'DBG chunk t={t} nD={len(Ds)} m={m} digits={len(digits)} why={why} z0={z0}')
            if digits:
                mid=rle(''.join(Y0.get(c) for c in range(1+3*m,digits[0][1])))
                if mid!=getattr(run,'lastmid',None): log(f'MID t={t+Ds[0][0]} n={n} L={readL(Y0,m)} z={z0} Zdigits={"".join(d[0] for d in digits)} cap=2^{sum(map(dbits,digits))} mid={mid}'); run.lastmid=mid
            if digits and z0 is not None:
                rows=[];y=[]; KEYS=keyset(digits)
                for j in range(len(Ds)-1):
                    iL=readL(Ds[j][1],m) or 0
                    f=zfeat(digits,z0+j,z0+j+1)
                    rows.append([1,tones(iL)]+[f.get(k,0) for k in KEYS]); y.append(Ds[j+1][0]-Ds[j][0])
                A=np.array(rows,float); yy=np.array(y,float)
                c,_,_,_=np.linalg.lstsq(A,yy,rcond=None)
                err=np.abs(A@c-yy).max()
                # check that between consecutive D events only L and Z digits change
                zc=set()
                for d in digits: zc|=set(range(d[1],d[1]+(4 if d[0]=='w' else 1)))
                cap=1<<sum(map(dbits,digits))
                iL=readL(Ds[-1][1],m); zz=z0+len(Ds)-1
                okz = readz(Ds[-1][1],digits)==zz and readL(Ds[-1][1],m)==readL(Ds[0][1],m)+len(Ds)-1 \
                      and same_outside(Ds[0][1],Ds[-1][1],zc|set(range(1,1+3*m)))
                if iL is None: okz=False; iL=0
                room=cap-1-zz; left=(1<<m)-1-iL
                N=min(room,left)-8
                go=False
                if okz and N>K:
                    Xb=Ds[-1][1]
                    tot,why2=measured_jump(Xb,B,m,digits,iL,zz,N)
                    go = tot is not None
                    if not go: log(f'MEASURE-FAIL t={t} {why2}')
                    elif err<1e-6:
                        # cross-check with the sample fit when the fit is identifiable
                        tf = c[0]*N + c[1]*sum_tones(iL,N)
                        zt=ztrans_counts(digits,zz,N)
                        for ki,k in enumerate(KEYS): tf+=c[2+ki]*zt[k]
                        v=np.array([N,sum_tones(iL,N)]+[zt[k] for k in KEYS],float)
                        _,sv,vt=np.linalg.svd(A); sv=np.concatenate([sv,np.zeros(vt.shape[0]-len(sv))])
                        nulls=vt[sv<1e-8*sv[0]]
                        resid=(np.abs(nulls@v).max() if len(nulls) else 0)/max(1,np.abs(v).max())
                        if resid<1e-12 and abs(tf-tot)>1e-6*abs(tot): log(f'FITDIFF t={t} fit={tf:.6g} meas={tot}')
                if go and VALIDATE:
                    Nv=min(N,VALIDATE)
                    tv,_=measured_jump(Xb,B,m,digits,iL,zz,Nv,nrand=0)
                    Xv=writeL(Xb,m,iL+Nv); Xv,_=writez(Xv,digits,zz+Nv)
                    ov=seg(Xb.tape,Xb.org,B,'D',B,10**15,tv,1)
                    Y=Cfg(ov[5],int(ov[4]))
                    okv= ov[0]=='MAX' and ov[2]=='D' and int(ov[3])==B and same_outside(Xv,Y,set())
                    log(f'VALIDATE N={Nv} steps={tv} ok={okv}')
                    if not okv: log('VALIDATION FAILED'); return
                if go:
                    Xn=Ds[-1][1]
                    Xn=writeL(Xn,m,iL+N); Xn,ov=writez(Xn,digits,zz+N)
                    assert ov==0
                    t+= Ds[-1][0] + tot
                    run.snap=(t,n,describe(Xn,m,digits,B))
                    sig=run.snap[2].split(' | ',1)[1]
                    if sig!=getattr(run,'lastsig',None):
                        log(f"STRUCT t={t} n={n} m={m} boff={B-n-5} ncap={cap.bit_length()-1} {sig}"); run.lastsig=sig
                    if getattr(run,'pending',False):
                        log(f"BOUNDARY-AFTER t={t} n={n} {run.snap[2]}"); run.pending=False
                    log(f"  JUMP at L={iL} z={zz} cap=2^{cap.bit_length()-1} room={room} left={left} N={N} -> t={t}")
                    X=Xn; jumped=True
                    if os.environ.get('JUMPS'): open(os.environ['JUMPS'],'a').write(json.dumps(dict(tape=X.tape,org=X.org,B=B,n=n,t=t,m=m,iL=iL+N,z=zz+N,digits=digits))+'\n')
                    if os.environ.get('LASTJUMP'): open(os.environ['LASTJUMP'],'w').write(json.dumps(dict(tape=X.tape,org=X.org,B=B,n=n,t=t)))
            if not jumped and digits and z0 is not None and not okz and not getattr(run,'pending',False) and getattr(run,'snap',None):
                log(f"BOUNDARY-BEFORE t={run.snap[0]} n={run.snap[1]} {run.snap[2]}"); run.pending=True
            if not jumped and digits and z0 is not None and not getattr(run,'warned',False):
                log(f'NOJUMP t={t} err={err:.3g} okz={readz(Ds[-1][1],digits)==zz} okL={readL(Ds[-1][1],m)==readL(Ds[0][1],m)+len(Ds)-1} same={same_outside(Ds[0][1],Ds[-1][1],zc|set(range(1,1+3*m)))} N={N} m={m}')
                run.warned=True
            if not jumped:
                # advance to the last D event of the chunk
                t+=Ds[-1][0]; X=Ds[-1][1]
        if t>=tmax: break
    log(f"STOP {t}")

if __name__=="__main__":
    # usage: SEG=/tmp/seg [SEGNEAR=/tmp/segnear] python3 jumper.py start.json TMAX OUT   (tape of start.json: 0 1^n rest, step t)
    S=json.load(open(sys.argv[1])); tmax=float(sys.argv[2])
    out=open(sys.argv[3],'w')
    def log(x): out.write(x+'\n'); out.flush(); print(x[:200],flush=True)
    run((S['n'],'0'+'1'*S['n']+S['rest']),S['t'],tmax,log)
