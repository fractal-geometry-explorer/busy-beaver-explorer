import os
# Greedy driver for DeepMind's engine: from a config, emit commands until the glider (qJ) or a halt.
import sys, time
from engine import *
DIG=sorted(Q0, key=lambda p:-len(Q0[p]))
def count_W(r):
    # shortcut (checked equal to count_W_slow on 206k real inputs): a leading W-run counts in full
    k=0
    while r and r[0][0]==W: k+=r[0][1]; r=r[1:]
    return k+count_W_slow(r)
def count_W_slow(r):
    # max n with remove_exact(W,n,r) ok, via doubling+bisection
    if remove_exact(W,1,r) is None: return 0
    lo,hi=1,2
    while remove_exact(W,hi,r) is not None: lo,hi=hi,hi*2
    while hi-lo>1:
        mid=(lo+hi)//2
        if remove_exact(W,mid,r) is not None: lo=mid
        else: hi=mid
    return lo
def parse_digits(r, maxd=10000):
    xs=[]
    while len(xs)<maxd:
        best=None
        for p in DIG:
            r1=remove_one(Q0[p],r)
            if r1 is not None:
                n=count_W(r1)
                key=(n,len(Q0[p]))
                if best is None or key>best[0]: best=(key,p,n,r1)
        if not best: break
        _,p,n,r1=best
        r=remove_exact(W,n,r1) if n else r1
        xs.append((p,n))
    return xs
def max_t(xs, cap):
    def ok(t): return qZ_ok(t,xs)
    if not ok(1): return 0
    lo,hi=1,2
    while hi<=cap and ok(hi): lo,hi=hi,hi*2
    hi=min(hi,cap+1)
    while hi-lo>1:
        mid=(lo+hi)//2
        if ok(mid): lo=mid
        else: hi=mid
    return lo
def max_t_from(xs, cap, guess):
    # same result as max_t (largest feasible t, assuming feasibility is monotone), searched around a guess
    if guess is None: return max_t(xs, cap)
    def ok(t):
        if t>cap: return False
        return qZ_ok(t,xs)
    if ok(guess):
        lo=guess; step=1
        while ok(lo+step): lo+=step; step*=2
        hi=lo+step
    else:
        hi=guess; step=1
        while True:
            lo=hi-step
            if lo<=0: lo=0; break
            if ok(lo): break
            hi=lo; step*=2
        if lo==0:
            if not ok(1): return 0
            lo=1
    while hi-lo>1:
        mid=(lo+hi)//2
        if ok(mid): lo=mid
        else: hi=mid
    return lo
def try_b(c):
    if c[2]!=3: return None
    zl,zr,_,_=qk('R',c)
    l0=remove_one(UREV,zl)
    if l0 is None or not zeros(l0): return None
    k=count_W(zr)
    r0=remove_exact(W,k,zr) if k else zr
    xs=parse_digits(r0)
    # try shorter digit lists too? use full parse
    best=None
    for L in [len(xs)]:
        x0=xs[:L]; cur=x0; ts=[]
        while len(ts)<400:
            t=max_t_from(cur, 1<<100000, ts[-1] if ts else None)
            if t==0: break
            z=qZ_open(t,cur); ts.append(t); cur=z[1]
        if ts and (best is None or sum(ts)>sum(best[1])): best=(x0,ts)
    if best is None: return None
    cmd=('b',k,[[(best[1],best[0])]])
    c2=exec_cmd(cmd,c)
    assert c2 is not None
    return cmd,c2
def _scan_guess(s,c):
    q,d,sin,sout,ctx=SCANS[s]
    zl,zr,_,_=qk(d,c)
    side=zl if d=='L' else zr
    for w,n in side[:3]:
        if w==sin and n>1: return n
    for w,n in side[:4]:   # v4: rotated or multiple-length runs (huge counts make doubling search O(bits^2))
        if n>1 and len(w)%len(sin)==0: return n*(len(w)//len(sin))
        if n>1 and len(sin)%len(w)==0 and n>=len(sin)//len(w): return n//(len(sin)//len(w))
    return 1
def _cum_candidates(s,c):
    q,d,sin,sout,ctx=SCANS[s]
    zl,zr,_,_=qk(d,c)
    side=zl if d=='L' else zr
    tot=0; out=[]
    for w,n in side[:8]:
        tot+=n*len(w)
        if n>10**6: out.append(tot//len(sin))
    return out
def max_scan(s,c):
    if use_scan(s,1,c) is None: return 0
    # v4: with astronomically long runs, guess the answer from cumulative cell counts and check it locally
    for G in reversed(_cum_candidates(s,c)):
        for k in range(G+2,max(G-14,1),-1):
            if use_scan(s,k,c) is not None:
                if use_scan(s,k+1,c) is None: return k
                break
    g=_scan_guess(s,c)
    lo=1
    if g>1 and use_scan(s,g,c) is None:   # v4: try just below the guess before a full binary search
        for k in range(g-1,max(g-12,1),-1):
            if use_scan(s,k,c) is not None:
                if use_scan(s,k+1,c) is None: return k
                break
        g=1   # v4: the guess was wrong; fall back to exponential search from 1 (cost ~ log of the answer)
    if g>1:
        if use_scan(s,g,c) is not None:
            lo=g
            for k in (g+1,g+2,g+3):
                if use_scan(s,k,c) is None: return k-1
                lo=k
        else:
            hi=g
            while hi-lo>1:
                mid=(lo+hi)//2
                if use_scan(s,mid,c) is not None: lo=mid
                else: hi=mid
            return lo
    step=1   # v4: gallop on the difference from lo (cost ~ log of the excess, not of the answer)
    hi=lo+step
    while use_scan(s,hi,c) is not None:
        lo=hi; step*=2; hi=lo+step
        if step==2**6 and os.environ.get('SCANDBG'):
            q,d,sin,sout,ctx=SCANS[s]; zl,zr,_,_=qk(d,c); side=zl if d=='L' else zr
            print('GALLOP',s,d,''.join(map(str,sin)),'guess bits',g.bit_length(),[(''.join(map(str,w)),n if n<10**9 else 'b%d'%n.bit_length()) for w,n in side[:6]],flush=True)
    while hi-lo>1:
        mid=(lo+hi)//2
        if use_scan(s,mid,c) is not None: lo=mid
        else: hi=mid
    return lo
KEEP=64
def cells(xs): return sum(len(w)*n for w,n in xs)
def capped_scan(s,c):
    n=max_scan(s,c)
    if n==0: return 0
    d=SCANS[s][1]
    # shrink n while the far side left over is shorter than KEEP cells
    lo,hi=0,n
    def rem(k):
        c2=use_scan(s,k,c); return cells(c2[0] if d=='L' else c2[1])
    r_n=rem(n)
    if r_n>=KEEP: return n
    # v4: rem(k) falls by ~len(sin) cells per unit of k; jump close to the answer, then adjust locally
    L=len(SCANS[s][2]); k=max(0,n-((KEEP-r_n)//L+1))
    for _ in range(64):
        if k<=0: break
        if rem(k)>=KEEP:
            if k+1>n or rem(k+1)<KEEP: return k
            k+=1
        else: k-=1
    lo,hi=0,n
    while hi-lo>1:
        mid=(lo+hi)//2
        if rem(mid)>=KEEP: lo=mid
        else: hi=mid
    return lo if lo>0 else n
MAC_ORDER=sorted(MACROS, key=lambda m:-(len(MACROS[m][2])+len(MACROS[m][3])))
NEW={}   # synthesized macros
def flat_side(xs,need):
    out=[]
    for w,n in xs:
        if len(out)>=need: break
        reps=min(n,(need-len(out))//max(1,len(w))+1)
        out.extend(list(w)*reps)
    while len(out)<need: out.append(0)
    return out[:need]
def synth(c, maxsteps):
    # raw-simulate up to maxsteps steps on a window, stop early when a library command applies
    l,r,q,_=qk('R',c)
    WIN=4000
    L=flat_side(l,WIN); R=flat_side(r,WIN)
    tape={}
    for i,b in enumerate(R): tape[i]=b
    for i,b in enumerate(L): tape[-1-i]=b
    h=0; lo=hi=0; st=q; n=0
    best=None
    while n<maxsteps:
        b=tape[h]; tr=QI[(st,b)]
        if tr is None: return ('HALT',n)
        q2,w,d=tr; tape[h]=w; h+= 1 if d=='R' else -1; st=q2; n+=1
        lo=min(lo,h); hi=max(hi,h)
        if lo<=-WIN+2 or hi>=WIN-2: break
        if n>=8 and n%4==0 or n==maxsteps:
            lin=tuple(L[:-lo]) if lo<0 else ()
            rin=tuple(R[:hi+1])
            lout=[((tape[i],),1) for i in range(h-1,lo-1,-1)]
            rout=[((tape[i],),1) for i in range(h,hi+1)]
            mac=(q,'R',lin,rin,st,'R',compress(lout),compress(rout))
            best=mac
            c2=apply_mac(mac,c)
            if c2 is not None and quick_known(c2): return ('MAC',mac,n)
    return ('MAC',best,n)
def compress(xs):
    out=[]
    for w,n in xs:
        out=out  # keep simple: single-symbol runs merged
        if out and out[-1][0]==w: out[-1]=(w,out[-1][1]+n)
        else: out.append((w,n))
    return out
def apply_mac(mac,c):
    MACROS['_tmp']=mac
    try: return apply_macro('_tmp',c)
    finally: del MACROS['_tmp']
def quick_known(c):
    if glider(c): return True
    if c[2]==3 and try_b(c) is not None: return True
    for s in SCANS:
        if use_scan(s,2,c) is not None: return True
    for m in MAC_ORDER:
        if apply_macro(m,c) is not None: return True
    return False
def drive(c, maxcmds=10**6, log=None, raw_budget=10**7):
    cmds=[]; raw=0; t0=time.time()
    while len(cmds)<maxcmds:
        if glider(c): return 'GLIDER',cmds,c
        r=try_b(c)
        if r: cmds.append(r[0]); c=r[1]; continue
        hit=None
        for m in MAC_ORDER:
            c2=apply_macro(m,c)
            if c2 is not None and c2[2]==3:
                r2=try_b(c2)
                if r2: hit=(m,c2); break
        if hit:
            cmds.append(('m',hit[0])); c=hit[1]; continue
        bs=None
        for s in SCANS:
            n=capped_scan(s,c)
            if n and (bs is None or n>bs[1]): bs=(s,n)
        if bs and bs[1]>=2:
            cmds.append(('s',bs[0],bs[1])); c=use_scan(bs[0],bs[1],c); continue
        done=False
        for m in MAC_ORDER:
            c2=apply_macro(m,c)
            if c2 is not None:
                cmds.append(('m',m)); c=c2; done=True; break
        if done: continue
        if bs:
            cmds.append(('s',bs[0],bs[1])); c=use_scan(bs[0],bs[1],c); continue
        res=synth(c,2000)
        if res[0]=='HALT': return 'HALT',cmds,c
        mac,n=res[1],res[2]
        name='n%d'%len(NEW); NEW[name]=mac; MACROS[name]=mac; MAC_ORDER.append(name)
        raw+=n
        if raw>raw_budget: return 'RAWBUDGET',cmds,c
    return 'MAXCMDS',cmds,c
def size(c):
    return sum(len(w)*n for w,n in c[0])+sum(len(w)*n for w,n in c[1])
if __name__=="__main__":
    which=sys.argv[1]
    if which=='A': c=CFGS[0]
    else: c=step(([],[],2,'R'))
    res,cmds,cf=drive(c, maxcmds=int(sys.argv[2]))
    print(res,len(cmds),'new macros',len(NEW),'tape len %.3e'%size(cf))
    print(cf[2],cf[3],[(len(w),n) for w,n in cf[0]][:20],[(len(w),n) for w,n in cf[1]][:20])
