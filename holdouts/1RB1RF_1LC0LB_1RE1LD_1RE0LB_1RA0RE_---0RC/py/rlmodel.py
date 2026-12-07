"""Whole-tape epoch model of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC through every regime (7 December 2026).

The counter L is cut out as in epochs.py (A-mode 3*2^w bounces, E-mode 3*2^(w-1)); the window is simulated cell by
cell and the block is a run-length tape of 4-cell words.  Exact parts: a run of equal words that the head crosses
in one state and leaves on the far side in the same state is rewritten in one go; E-mode adds 32 per 243 bounces to
the block's low number (epochs.py).  Accelerated part: when the window and the word sequence repeat three times with
the same changes of the run lengths over the same number of bounces, the pattern is continued in one jump while
every shrinking run keeps at least 4 words (this is how the 4*10^10-word walk of a travelling "2 1" is skipped).

  python3 rlmodel.py W          # epochs 13..W, one line each: the flip digits, t, and the block at the end of A-mode
"""
import sys, time
from epochs import T, I0, GF, G13, T0, eperiod
INF = None
class Flag(Exception): pass
def wstr(w): return ''.join(map(str, w))
DN = {(0,1,1,0): '0', (0,0,1,0): '1', (1,1,1,0): '2', (0,0,0,0): 'h', (1,0,0,1): 'r'}
class Tape:
    def __init__(s,win,segs):
        s.win=bytearray(int(c) for c in win); s.segs=[[tuple(int(c) for c in w),k] for w,k in segs]+[[(0,0,0,0),INF]]
        s.sends={'A':0,'E':0}; s.steps=0
    def norm(s):
        out=[]
        for w,k in s.segs:
            if k==0: continue
            if out and out[-1][0]==w and out[-1][1] is not INF:
                if k is INF: out[-1][1]=INF
                else: out[-1][1]+=k
            else: out.append([w,k])
        s.segs=out
    def word_run(s,w,off,st):
        """run on one word from offset off in state st until the head leaves; return (word, side, state, steps) side -1/+1, or HALT"""
        c=list(w); n=0
        while 0<=off<4:
            tr=T[(st,c[off])]
            if tr is None: return None
            a,mv,nx=tr; c[off]=a; off+=mv; st=nx; n+=1
            if n>10000: raise Flag('loop in word')
        return tuple(c),(1 if off>=4 else -1),st,n
    def bounce(s,st):
        pos=0; win=s.win
        while True:
            if pos>=0 and pos<63:
                tr=T[(st,win[pos])]
                if tr is None: return 'HALT'
                a,mv,nx=tr; win[pos]=a; s.steps+=1
                if pos==62 and mv==1:
                    if nx in(0,4): s.sends['A' if nx==0 else 'E']+=1
                    st=nx; r=s.block(nx)
                    if r=='HALT': return r
                    st=r; pos=62; continue
                pos+=mv; st=nx
                if pos<0: return st
            else: raise Flag('pos')
    def block(s,st):
        """head enters segment 0 from the left in state st; returns state when it comes back into the window"""
        si=0; side=-1  # entering from the left edge
        segs=s.segs
        while True:
            if si<0: return st
            w,k=segs[si]
            if k is INF:
                segs.insert(si,[w,1]); w,k=segs[si]; segs[si+1][1]=INF
            off=0 if side==-1 else 3
            if k>1:
                r=s.word_run(w,off,st)
                if r is None: raise Flag('halt inside a run')
                w2,out,st2,n=r
                if st2==st and out==-side:
                    segs[si][0]=w2; s.steps+=n*k
                    si+=out; st=st2; continue
                # split off the edge word
                if side==-1:
                    segs[si][1]=k-1; segs.insert(si,[w,1])
                else:
                    segs[si][1]=k-1; segs.insert(si+1,[w,1]); si+=1
            r=s.word_run(segs[si][0],off,st)
            if r is None: return 'HALT'
            w2,out,st2,n=r; segs[si][0]=w2; s.steps+=n; st=st2
            si+=out; side=-out
            if si>=len(segs): raise Flag('ran off')
    def key(s):
        return (bytes(s.win),tuple(w for w,k in s.segs))
    def counts(s):
        return [k for w,k in s.segs]
    def show(s,maxw=12):
        out=[]
        for w,k in s.segs:
            out.append(('%s^%s'%(DN.get(w,wstr(w)),'inf' if k is INF else k)) if k!=1 else DN.get(w,wstr(w)))
        return ' '.join(out)
def run_mode(tp,mode,budget,log=None,jump=True):
    """run budget bounces with the reflector returning mode; jumps over repeating patterns"""
    st0=0 if mode=='A' else 4
    done=0; hist={}; jumps=0
    while done<budget:
        tp.norm()
        if jump:
            kk=tp.key(); cnt=tp.counts(); snap=(done,cnt,dict(tp.sends),tp.steps)
            if kk in hist:
                h=hist[kk]; h.append(snap)
                if len(h)>=3:
                    (b0,c0,s0,t0),(b1,c1,s1,t1),(b2,c2,s2,t2)=h[-3:]
                    d1=[(None if y is INF else y-x) for x,y in zip(c0,c1)]; d2=[(None if y is INF else y-x) for x,y in zip(c1,c2)]
                    if d1==d2 and b1-b0==b2-b1 and any(d for d in d2 if d):
                        db=b2-b1; n=(budget-done)//db-1
                        for c,d in zip(c2,d2):
                            if d and d<0: n=min(n,(c-4)//(-d))
                        if n>0:
                            for i,d in enumerate(d2):
                                if d: tp.segs[i][1]+=n*d
                            for x in 'AE': tp.sends[x]+=n*(s2[x]-s1[x])
                            tp.steps+=n*(t2-t1); done+=n*db; jumps+=1
                            hist={}
                            if log: log('jump %d periods of %d bounces'%(n,db))
                            continue
                    if len(h)>3: h.pop(0)
            else: hist[kk]=[snap]
            if len(hist)>4000: hist={}
        r=tp.bounce(st0); done+=1
        if r=='HALT': return ('HALT',done)
        if r not in(1,3): return ('LSTATE','ABCDEF'[r],done)
    return ('OK',done,jumps)
Z = (0,1,1,0); DV = {(0,1,1,0): 0, (0,0,1,0): 1, (1,1,1,0): 2}; VD = {v: k for k, v in DV.items()}
def low_split(tp):
    i=0
    while i<len(tp.segs) and not (tp.segs[i][0]==Z and tp.segs[i][1] is not INF and tp.segs[i][1]>=30): i+=1
    return i
def add_low(tp,add):
    i=low_split(tp); digs=[]
    for w,k in tp.segs[:i]:
        if w not in DV: raise Flag('low part word %s'%wstr(w))
        digs+= [DV[w]]*k
    v=sum(d*3**j for j,d in enumerate(digs))+add
    nd=[]
    while v: nd.append(v%3); v//=3
    nd+= [0]*max(0,len(digs)-len(nd))
    extra=len(nd)-len(digs)
    if tp.segs[i][1]-extra<30: raise Flag('zero run too short')
    tp.segs[i][1]-=extra
    tp.segs[:i]=[[VD[d],1] for d in nd]; tp.norm()
    return nd
def epoch(tp,w,log):

    Gs=''.join(map(str,tp.win[:28])); assert ''.join(map(str,tp.win[28:44]))=='0011'*4, 'E-mode starts with t != 0'
    p,per=eperiod(Gs); assert per==243
    N=3*2**(w-1)
    if N<=p+per: r=N; q=0
    else: q=(N-p)//per; r=N-q*per
    e0=dict(tp.sends)
    res=run_mode(tp,'E',r,jump=False)
    if res[0]!='OK': return res
    i=low_split(tp)
    pre=tp.show()
    nd=add_low(tp,32*q)
    tp.sends['A']+=32*q
    flip=dict(t=''.join(map(str,tp.win[28:44])),v=''.join(map(str,nd)),Eemode=tp.sends['E']-e0['E'])
    e1=dict(tp.sends)
    res=run_mode(tp,'A',3*2**w,log=None)
    return ('OK',flip,res,tp.sends['E']-e1['E'])
if __name__ == '__main__':
    W = int(sys.argv[1])
    tp = Tape(G13 + T0 + I0, [('0110', 2643)])      # E-mode start of w = 13: 2643 zero words (odo.c)
    T0_ = time.time()
    for w in range(13, W + 1):
        r = epoch(tp, w, None)
        if r[0] != 'OK': print(w, 'STOP', r, tp.show()); break
        _, flip, res, EA = r
        if res[0] != 'OK': print(w, 'STOP in A-mode', res, tp.show()); break
        print(w, 'flip v', flip['v'][:30], 'len', len(flip['v']), 't', flip['t'], '| end of A-mode:', tp.show()[:300],
              '| %.1fs' % (time.time() - T0_), flush=True)
