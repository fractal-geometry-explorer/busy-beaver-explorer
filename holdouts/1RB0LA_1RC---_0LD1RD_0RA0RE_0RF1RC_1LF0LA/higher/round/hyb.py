import subprocess,os
import re
"""Hybrid cycle: value model; at a merge, the jump simulator for (arrival -> merged counter) and (overflow -> restart),
the value model for the merged counter's run through the staircase."""
from h import *; import h, model, re, time
from model import M, Z2, cap, NDv, req, Fail, norm
parse=h.parse_shared      # the tapes of a large merge have tens of millions of runs: small ones are shared objects
E_=model.E
RL={'m':'0110111','0':'011011','1':'01110111','2':'0111011','3':'011101111'}   # digit cells, left to right
CL={k:len(v) for k,v in RL.items()}; DV={'m':-1,'0':0,'1':1,'2':2,'3':3}
def runs_of(bits):
    return [run(int(m[0][0]),len(m[0])) for m in re.finditer('0+|1+',bits)]
def norm(runs):
    """model.norm with shared runs (h.run): zero lengths dropped, neighbours of one symbol joined"""
    o=[]; pa=None; pb=0
    for a,b in runs:
        if b==0: continue
        if a==pa: pb+=b
        else:
            if pa is not None: o.append(run(pa,pb))
            pa,pb=a,b
    if pa is not None: o.append(run(pa,pb))
    return o
def tdig_run(st, W):
    """merged counter (top digit fixed) from state st through W (true right side, head cell included) to its maximum on blank"""
    steps=[]; i=0; carry=0; odd=False; nob=0
    while True:
        if i>=len(W): break
        Z=W[i][1]-carry; req(W[i][0]==0 and Z>=0,'tdig: gap expected')
        if carry==0 and not odd and i>=nob and model.batchable(Z,st['v'],st['n']):
            b=model.batch(W,i,st['v'],st['n'])          # a run of plain steps at once (see model.batch)
            if isinstance(b,tuple):
                st['T']+=b[2]; st['v']=b[1]; st['n']+=b[0]; steps.extend(['even']*b[0]); i+=2*b[0]; continue
            nob=i+2*model.MINB
        if carry==0 and not odd and Z==E_[0][1] and W[i:i+4]==E_:
            req(st['v']%4==0,'tdig E mod 4'); req(cap(st['v']+3,st['n']),'tdig E cap')
            req(i+4>=len(W) or (W[i+4][0]==0 and W[i+4][1]>=5),'tdig E: 5 zeros behind')
            st['T']+=25; st['v']=64*st['v']+191; st['n']+=3; steps.append('E'); i+=4; carry=1; continue
        carry=0; zz=Z
        if odd:
            v,n=st['v'],st['n']; K=min(zz//2, M(n+1)-4*(v-2)) if i+1<len(W) else None
            if K is None: K=2*n+5      # blank behind: take the K the rule needs, the rest is counted below
            req(n>=1 and cap(v,n) and NDv(v,n),'tdig odd'); req(2*n+5<=K,'tdig odd K'); req(cap(4*(v-2)+K,n+1),'tdig odd cap2')
            st['T']+=11+2*K; st['v']=4*(v-2)+K; st['n']=n+1; steps.append('odd'); odd=False; zz-=2*K
        last = i+1>=len(W)
        if last: break
        hz=zz//2; nv=st['v']+hz     # nv <= M(n), decided from the size where possible (M(n) >= 2^(2n+1) for n >= 1)
        req((st['n']>=1 and 0<=nv and nv.bit_length()<=2*st['n']+1) or nv<=M(st['n']),'tdig: overflow before the end of the staircase')
        st['T']+=2*hz; st['v']=nv
        req(W[i+1]==[1,6],'tdig: mark expected')
        if zz%2: odd=True; i+=2; carry=4; continue
        st['T']+=6; st['v']*=4; st['n']+=1; steps.append('even'); i+=2
    req(not odd,'tdig: odd marker at the very end')
    c=M(st['n'])-st['v']; req(c>=0,'tdig cap'); st['T']+=2*c; st['v']+=c
    return st, steps
P0=[[1,3],[0,1],[1,2],[0,1],[1,5],[0,1]]
def expand(v,n):
    """digits (lowest first, in m012) of the unique expansion of v with n+1 digits from {-1,0,1,2}; None if there is none.
    v + (4^(n+1)-1)/3 has the same digits, each raised by one, as a plain base-4 number: linear time."""
    u=v+(4**(n+1)-1)//3
    if u<0 or u.bit_length()>2*n+2: return None
    hx='%x'%u; out=[]
    for ch in reversed(hx):
        x=int(ch,16); out.append('m012'[x&3]); out.append('m012'[x>>2])
    out+=['m']*(n+1-len(out))
    if any(c!='m' for c in out[n+1:]): return None
    return ''.join(out[:n+1])
def walker_tape(r,a=None):
    """tape of the lone walker a few increments before it reaches the remains (digits = the unique expansion of its value)"""
    if a is None:
        try: model.cycle(r); return None,None
        except model.Arrive as e: a=e
    st=a.st; i=a.i; zz=a.zz; W=[[0,r[0][1]-21]]+r[1:]         # r is normalised
    n=st['n']; j=4+(st['v']-1)%4
    if st.get('since',0)<2*n+12+j or zz<2*j+2: return None,None
    v=st['v']-j; T=st['T']-2*j; dig=expand(v,n)
    if dig is None or dig[0]!='1': return None,None
    x=T-sum(CL[c] for c in dig)
    if x<1: return None,None
    L=[list(q) for q in P0]
    for k in reversed(st['ks']): L+=[[1,k+2],[0,1],[1,2],[0,1]]
    L+=[[1,x+2]]+runs_of('0'+'0111'+''.join(RL[c] for c in reversed(dig))+'01')
    return norm(L), norm([[0,2*j+zz%2]]+W[i+1:])
NOCHAIN=False
NOSTANDIN=False
MEMMAX=6e9
NOSWEEP=False; SWEEPMIN=12; KEEP=2
SWEEPSTAND=[[0,77],[1,6],[0,6],[1,12],[0,2],[1,4]]
PH=10**7
NOARRIVE=False
def arrive(L1,r1,X0=4096):
    """The walker's arrival at the remains, by plain simulation (arrive.c) on a reduced tape: trail blocks dropped and
    the walker's wall replaced by 1^X0. The stretch does not touch anything left of the wall and changes the wall
    only by a few cells (checked against the jump simulator). Returns the left side at the first moment the machine
    is in state C on blank tape, or None."""
    exe=os.path.join(HERE,'arrive')
    if not os.path.exists(exe): return None
    p=len(P0); nb=0
    while p+4*nb+3<len(L1) and L1[p+4*nb][0]==1 and L1[p+4*nb+1:p+4*nb+4]==[[0,1],[1,2],[0,1]]: nb+=1
    j=p+4*nb
    if L1[:p]!=[list(q) for q in P0] or j>=len(L1) or L1[j][0]!=1 or L1[j][1]<100: return None
    import tempfile
    d=tempfile.mkdtemp()
    try:
        open(os.path.join(d,'L'),'w').write(fmt([[1,X0]]+L1[j+1:])); open(os.path.join(d,'R'),'w').write(fmt(r1))
        out=subprocess.run([exe,os.path.join(d,'L'),os.path.join(d,'R')],capture_output=True,text=True).stdout.split('\n')
    finally:
        import shutil; shutil.rmtree(d)
    hd=out[0].split()
    if len(hd)!=6 or hd[0]!='steps' or int(hd[5])<X0//2: return None      # the head must stay away from the wall's left end
    Lp=parse(out[1][2:])
    if Lp[0]!=[1,int(hd[3])]: return None
    return L1[:j]+[[1,L1[j][1]+Lp[0][1]-X0]]+Lp[1:]
HERE=os.path.dirname(os.path.abspath(__file__))
NOREM=False
_REM={}
def rem_step(st):
    K,sepL,R,S=st; K+=1
    j=0; stopped=False
    while True:
        # next site at or after j: separator before R[j] is 2
        while j<len(R) and (sepL if j==0 else S[j-1])!=2: j+=1
        if j>=len(R): break
        if j==0:
            if K<1: raise Fail('no bulk')
            R.insert(0,6); S.insert(0,2); sepL=1; K-=1; j=1
        a=R[j-1]; b=R[j]
        if a==3:
            if j-1==0:
                if sepL!=1 or K<1: raise Fail('i: left')
                R.insert(0,6); S.insert(0,1); K-=1; j+=1
            if S[j-2]!=1: raise Fail('i: sep')
            R[j-2:j+1]=[R[j-2]+3+b]; del S[j-2:j]; stopped=True; break
        elif a>=6 and a%3==0:
            if b<3: raise Fail('ii: b')
            R[j-1:j+1]=[a-6,3,b+3]; S[j-1:j]=[1,1]
            if a==6:
                if j-1==0:
                    sepL+=1
                    if sepL>2: raise Fail('sepL')
                else:
                    S[j-2]+=1
                    if S[j-2]>2: raise Fail('sep>2')
                del R[j-1]; del S[j-1]; j=j+1      # runs now: ...,3,b+3 ; continue right of b+3
            else: j=j+2
            j+=0
        else: raise Fail('run %d before 00'%a)
    if not stopped:
        b=R[-1]
        if b<7: raise Fail('end')
        if b==7:
            if len(R)==1:
                sepL+=1
                if sepL>2: raise Fail('end sepL')
            else:
                S[-1]+=1
                if S[-1]>2: raise Fail('end sep')
        else: R[-1]=b-7; R.append(7); S.append(1)
    return [K,sepL,R,S]
def rem_runs(st):
    K,sepL,R,S=st; out=[run(1,7)]+[run(0,1),run(1,6)]*K+[run(0,sepL)]      # shared runs: K is the digit count
    for i,r in enumerate(R):
        out.append(run(1,r))
        if i<len(S): out.append(run(0,S[i]))
    return out
def rem_rule(n):
    """REM(n) by the counting rule: REM(1) = 1^7 0 1^6 0 1^3 0^2 1^7; one step per further digit adds a cell 0 1^6 after
    the leading 1^7 and sends a signal through the double blanks from left to right. At 1^a 0^2 1^b with a = 3 the
    piece 0 1^3 0^2 1^3 becomes 1^6 and the signal dies; with a >= 6 the piece 1^6 0^2 1^3 becomes 0 1^3 0 1^6 and
    the signal goes on; a signal that reaches the end puts a blank before the last 1^7. Any other shape raises Fail.
    Checked against the plain simulation p3rem.c (rem_check.py)."""
    st=[1,1,[3,7],[2]]
    for _ in range(n-1): st=rem_step(st)
    return rem_runs(st)
REMSIM=False
def rem_sim(n,ck=None,deadline=None):
    """remains left by the merged counter with n digits 2 (plain simulation, chk p3rem.c; independent of the wall and of the left side)"""
    if n not in _REM:
        exe=os.path.join(HERE,'p3rem')
        env=dict(os.environ)
        if ck: env['P3_CKPT']=ck
        if ck and deadline is not None: env['P3_DEADLINE']=str(int(deadline))
        pr=subprocess.run([exe,str(n)],capture_output=True,text=True,env=env)
        if pr.returncode==75: raise Deadline()         # state saved in ck; the next call resumes
        out=pr.stdout.strip().split('\n')
        req(len(out)==2 and out[0].split()[2:6]==['first','1296','mark','6'] and out[0].split()[-1]==str(3*n+6) and out[1].startswith('REM: 1^7'),'rem: '+out[0][:80])
        _REM[n]=parse(out[1][5:])
    return [list(q) for q in _REM[n]]
def rem(n,ck=None,deadline=None):
    if REMSIM: return rem_sim(n,ck,deadline)
    return rem_rule(n)
def back(X,W,tp,n,ck=None,deadline=None):
    """The merged counter (top digit tp, n digits 2, lowest digit 1) at its maximum on blank tape, wall W, left side
    X = P0 + trail blocks 1^k 0 1^2 0: the next restart is  0^(k1-26) 1^6, 0^(k-2) 1^6 for each later block,
    0^G REM(n), with G = W+3n+6 for tp = 2 and W + 2*4^(n+1) + 3n+7 for tp = 1. Returns None if the shape is another."""
    X=norm(X); p=[list(q) for q in P0]
    if tp not in '12' or X[:len(p)]!=p or (len(X)-len(p))%4 or len(X)==len(p): return None
    ks=[]
    for j in range(len(p),len(X),4):
        if X[j][0]!=1 or X[j+1:j+4]!=[[0,1],[1,2],[0,1]]: return None
        ks.append(X[j][1])
    if ks[0]<26+26: return None
    g=[[0,ks[0]-26],[1,6]]
    for k in ks[1:]: g+=[[0,k-2],[1,6]]
    G=W+3*n+6 if tp=='2' else W+2*4**(n+1)+3*n+7
    return g+[[0,G]]+rem(n,ck,deadline)
TAIL2=parse('0^2 1^3 0^1 1^3 0^1 1^2 0^1 1^3 0^1 1^3 0^1 1^1')
def chain(line,L=None,top=None):
    """Overflow chain of a lone counter 1 2^(n-1) at its maximum on blank tape (checked against the simulator):
    X 1^W(n) 0^2 [1 2^(n-1)] 01  ->  X 1^(2*4^n) 0 1^2 0 1^W(n-1) 0^2 [1 2^(n-2)] 01,  W(2) = 20, W(n) = 4W(n-1)+9n+6,
    repeated down to n = 2. Returns the left side at n = 2 and the number of stages skipped."""
    m=re.match(r'J \d+ pos \S+ n=(\d+) tp=L wall=(\S+) deb=\d+ dig=(\S+) R: FULL L:(.*) R:\s*$',line)
    req(m is not None,'chain: line'); n=int(m[1]); w=pnum(m[2]); L=parse(m[4]) if L is None else L
    req(m[3]=='1'+'2'*(n-1) and n>=2,'chain: not at maximum')
    W=2*4**n-3*n-6                  # W(2) = 20, W(n) = 4 W(n-1) + 9n + 6
    req(w==W,'chain: wall is not W(n)')
    tail=parse('0^2 1^3 0^1')+parse('1^3 0^1 1^2 0^1')*(n-1)+parse('1^3 0^1 1^3 0^1 1^1')
    req(L[-len(tail)-1:]==[[1,w]]+tail,'chain: tape shape'); X=L[:-len(tail)-1]; n0=n
    # the walls W(n) are a closed form (checked above for the first); the new blocks 2*4^n = 2^(2n+1) stay symbolic
    if top is not None and n0-2>=SWEEPMIN and not NOSWEEP:
        # for the sweep rule: only the top blocks and the next block's run (the rest never exists as a list)
        return X+[x for k in range(n,n-top,-1) for x in ([1,Pow(2*k+1)],run(0,1),run(1,2),run(0,1))]+[[1,Pow(2*(n-top)+1)]], n0-2
    X=X+[x for k in range(n,2,-1) for x in ([1,Pow(2*k+1)],run(0,1),run(1,2),run(0,1))]
    return X+[[1,20]]+[list(q) for q in TAIL2], n0-2
def trim():
    """hand freed memory back to the system before a simulator run (the two share the machine's memory)"""
    import gc, ctypes
    gc.collect()
    try: ctypes.CDLL('libc.so.6').malloc_trim(0)
    except Exception: pass
def cycle(r, info=None, ck=None, deadline=None, arr=None, own=False):
    """one cycle of the restart tape r; arr: the Arrive already raised for r by the model (the climb is not redone);
    own: r may be emptied once the walker's tape is made (the caller has saved it and keeps no other copy), so that
    a large merge has the memory of the old tape and of its shared gaps for itself"""
    if arr is None:
        try:
            r2,steps,st=model.cycle(r); return r2,'model'
        except model.Arrive as e: arr=e
    t0=time.time()
    L1,r1=walker_tape(r,arr); Lh=None
    short=L1 is not None
    if own and short:
        import sp
        del r[:]; sp._SE.clear(); sp._SH.clear(); trim()
    fl='Tx1r' if NOCHAIN else 'JFSTx1r'
    if L1 is not None and not NOARRIVE:
        Lh=arrive(L1,r1)
        if Lh is not None:
            L1,r1=Lh,[[0,1]]
            if info is not None: info['arrive']=True
    real=None
    def standin(L):
        """(L with small stand-ins PH+q for the huge trail blocks, ([(index, real length)], prefix)), or (L, None)"""
        if NOSTANDIN: return L,None
        walls=[ix for ix,x in enumerate(L) if x[0]==1 and x[1]>10**30 and L[ix+1:ix+2]==[[0,2]]]
        if not walls: return L,None
        # trail blocks 1^k 0 1^2 0 left of the walker's wall only: the blocks right of it (made by the chain rule) are
        # turned into digits by the walker and must keep their exact lengths
        big=[(ix,x[1]) for ix,x in enumerate(L[:walls[0]]) if x[0]==1 and x[1]>10**30 and L[ix+1:ix+4]==[[0,1],[1,2],[0,1]]]
        if not big: return L,None
        cut=big[-1][0]+1
        Ls=[list(x) for x in L[:cut]]+L[cut:]
        for j,(ix,_) in enumerate(big): Ls[ix][1]=PH+j
        if info is not None: info.setdefault('standin',[]).append(len(big))
        return Ls,(big,[list(x) for x in Ls[:cut]])
    def unstand(L,real):
        if real is None: return L
        big,pre=real
        req(h.TOUCH[0] is not None and h.TOUCH[0]>=len(pre),'the simulator read a stand-in trail block')
        for j,(ix,k) in enumerate(big):
            if ix+3>=len(L) or L[ix]!=[1,PH+j] or L[ix+1:ix+4]!=[[0,1],[1,2],[0,1]]:
                raise Fail('trail block %d of %d (run %d) was touched'%(j,len(big),ix))
        L=[list(x) for x in L[:len(pre)]]+L[len(pre):]
        for ix,k in big: L[ix][1]=k
        return L
    # The trail blocks left of the wall are not touched in these stretches and are huge numbers (hundreds of thousands
    # of digits): the simulator gets small stand-ins and the real lengths are put back afterwards.
    if L1 is None: out=sim(r,10**15,fl,ckpt=ck and ck+'.p1',deadline=deadline)
    else:
        L1s,real=standin(L1)
        Lt=fmt(L1s); del L1,L1s,Lh                       # the tapes of a large merge are gigabytes as lists: drop each
        trim()
        out=sim(r1,10**15,fl,L=Lt,ckpt=ck and ck+'.p1',deadline=deadline); del Lt      # one as soon as its text exists
    if out[-1].startswith('J '):        # the old counter, at its maximum on blank tape: skip its overflow chain
        m0=re.match(r'(.* L: )(.*?)( R:.*)?$',out[-1])
        Lj=unstand(parse(m0[2]),real)                     # real blocks back before the chain rule adds its own
        Lc,nc=chain(out[-1],Lj,top=KEEP-1); del Lj
        if info is not None: info['chain']=nc
        # the stretch after the chain needs every chain block as an exact number in the simulator's text input
        Lcs,real=standin(Lc); del Lc
        if nc<SWEEPMIN or NOSWEEP:
            # the simulator holds every chain block as an exact number: nc^2/8 bytes
            req(nc*nc/8<MEMMAX,'merge too large for the simulator: the %d chain blocks need about %d MB of memory'%(nc,nc*nc/8e6))
            out=sim('0^1',10**15,'Tx1r',L=fmt(Lcs),ckpt=ck and ck+'.p1b',deadline=deadline)
        else:
            # After the chain the head sweeps left over the blocks, 16 steps a block: in state F on the last 1 of
            #   ... 1^B(k+1) 0 1^2 0 1^B(k) | 1^6 0^(B(k-1)-2) 1^6 ...   it goes to   ... 1^B(k+1) | 1^6 0^(B(k)-2) 1^6 0^(B(k-1)-2) ...
            # (B(k) = 2*4^k), from the bottom ... 0^30 1^6 0^6 1^12 0^2 1^4. The simulator starts in the middle of this
            # sweep with the top KEEP blocks left; the marks behind the first gap are stand-ins, and the run reports
            # that it never read them.
            kk=nc+3-KEEP; cutL=len(Lcs); base=cutL-1-4*(KEEP-1)       # Lcs ends after the top KEEP-1 blocks and one run
            req(all(Lcs[base+4*j][1]==Pow(2*(nc+2-j)+1) for j in range(KEEP)),'sweep: chain blocks')
            Rs=[[1,7],[0,(1<<(2*kk-1))-2],[1,6]]+SWEEPSTAND
            Lt=fmt(Lcs[:cutL]); del Lcs
            trim()
            out=sim(fmt(Rs),10**15,'Tx1r',L=Lt,ckpt=ck and ck+'.p1b',deadline=deadline,st='F'); del Lt
            req(out[-1].startswith('TDIG'),'sweep: '+out[-1][:60])
            req(h.TOUCH[1] is not None and h.TOUCH[1]>=len(SWEEPSTAND),'sweep: the simulator read a stand-in mark')
            head,sep,Rt=out[-1].partition(' R:'); Rt=Rt.split(); ns=len(SWEEPSTAND)
            req([[int(x[0]),pnum(x[2:])] for x in Rt[-ns:]]==SWEEPSTAND and len(Rt)>ns,'sweep: stand-in marks changed')
            # the true marks behind: gaps B(k)-2 for k = kk-2 .. 1, then 1^12 0^2 1^4
            rest=[' '.join('0^P%d-2 1^6'%(2*k+1) for k in range(k0,max(1,k0-65536),-1)) for k0 in range(kk-2,1,-65536)]
            out=[head+sep+' '+' '.join(Rt[:-ns]+rest+['0^6','1^12','0^2','1^4'])]; del rest
            if info is not None: info['sweep']=nc-KEEP
    if info is not None: info['short']=short
    last=out[-1]
    if last.startswith('RESTART'):      # no merged counter seen: plain fallback result
        req(real is None,'restart reached with stand-in blocks')
        g=parse(last.split(' R: ')[1]); g[0]=[g[0][0],g[0][1]+1]; return g,'sim'
    req(last.startswith('TDIG'),'P1: '+last[:60])
    m=re.match(r'TDIG (\d+) tp=(.) n=(\d+) wall=(\S+) dig=(\S+) L:(.*) R:(.*)',last)
    tp=m[2]; n=int(m[3])-1; wall=pnum(m[4]); dig=m[5]; L=unstand(parse(m[6]),real)
    if m[7].split()[:1] and m[7].split(None,1)[0][0]=='0': R=LazyRuns(m[7],1)     # the head cell is the first zero
    else: R=LazyRuns('0^1 '+m[7])
    if len(R)==1 and R[0]==[0,1]: R=[]
    del out,last,m
    st=dict(T=wall-2+sum(CL[c] for c in dig), v=int(dig[::-1].replace('m','0'),4)-int(''.join('1' if c=='m' else '0' for c in reversed(dig)),4), n=n)
    t1=time.time()
    st,steps=tdig_run(st,R)
    W=st['T']-(7*st['n']+8)+2
    # tape at the maximum: prefix (everything left of the wall), wall, 0, top digit, D2^n, D1, 0 1
    k=max(j for j,(a,b) in enumerate(L) if a==1 and b==wall)
    g=None if NOREM else back(L[:k],W,tp,st['n'],ck and ck+'.p3',deadline)
    if g is None:
        L2=norm(L[:k]+[[1,W]]+runs_of('0'+RL[tp]+RL['2']*st['n']+RL['1']+'01'))
        out=sim('0^1',10**15,'Px1r',L=fmt(L2),ckpt=ck and ck+'.p3',deadline=deadline)
        last=out[-1]; req(last.startswith('RESTART'),'P3: '+last[:60])
        g=parse(last.split(' R: ')[1]); g[0]=[g[0][0],g[0][1]+1]
    if info is not None: info.update(tp=tp,n0=n,n=st['n'],steps=len(steps),t1=t1-t0,t3=time.time()-t1,wall=W)
    return [run(a,pack(b)) for a,b in g],'merge'
