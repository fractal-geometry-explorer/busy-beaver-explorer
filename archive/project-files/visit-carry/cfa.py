"""Closed finite abstraction for a 'finite controller + counter side' machine.

Counter side (left or right): K concrete cells next to the head, then any word over the letter set LAM followed by
blank. LAM must be closed under the visit rules (V(w X) = w' V^k(X) with w' in LAM) and contain an all-zero letter
whose orbit absorbs carries, so that a visit to any such tail terminates and leaves a tail of the same form.
Entering the tail in the visit state F = one abstract visit (return in state B, head on the cell it left).
Entering it in another state = branch over the first letter. The other side is kept concrete (bounded by M).
If the reachable abstract set is finite and contains no halting transition, the machine never halts (from the
start configuration, which is checked to lie in the set)."""
import sys, itertools
from collections import deque
from visit_screen import parse
from lazy5 import visit_calls

def setup(tm, side, F, B, letters):
    T=parse(tm); inw=-1 if side=='L' else 1; f='ABCDEF'.index(F); b='ABCDEF'.index(B)
    LAM=[tuple(map(int,w)) for w in letters]
    for w in LAM:
        r=visit_calls(T,w,f,b,inw,limit=10000)
        assert r, ('no rule',w)
        assert absorb(r[0],LAM,0)==(), ('not closed',w,r[0])
    assert any(not any(w) for w in LAM), 'need a blank letter'
    return T,f,b,LAM

def absorb(pre, LAM, K):
    """pre (near first) longer than K: write pre = p + w1..wm (far part parsed into letters), |p| <= K, longest p"""
    n=len(pre)
    # parse suffixes: ok[i] = pre[i:] is a concatenation of letters
    ok=[False]*(n+1); ok[n]=True
    for i in range(n-1,-1,-1):
        ok[i]=any(tuple(pre[i:i+len(w)])==w and ok[i+len(w)] for w in LAM if i+len(w)<=n)
    for i in range(min(K,n),-1,-1):
        if ok[i]: return pre[:i]
    return None

def explore(tm, side, F, B, letters, K=12, KMAX=40, M=400, warm=10**5, maxstates=2*10**6, verbose=True):
    T,f,b,LAM=setup(tm,side,F,B,letters)
    # warm-up: raw run, then abstract
    tape={}; p=0; q=0
    for _ in range(warm):
        tr=T[(q,tape.get(p,0))]
        if tr is None: return dict(result='halted in warm-up')
        tape[p]=tr[0]; p+=tr[1]; q=tr[2]
    lo=min(tape); hi=max(tape)
    left=tuple(tape.get(i,0) for i in range(p-1,lo-1,-1)); right=tuple(tape.get(i,0) for i in range(p+1,hi+1))
    h=tape.get(p,0)
    if side=='R': left,right=right,left            # internally: C = counter side cells (near first), O = other side
    C,O=left,right
    def strip(x):
        x=list(x)
        while x and x[-1]==0: x.pop()
        return tuple(x)
    C=strip(C); O=strip(O)
    # counter side: concrete cells must parse into prefix + letters
    if len(C)>K:
        c2=absorb(C,LAM,K)
        if c2 is None:
            c2=None
            for k2 in range(K,len(C)+1):
                c2=absorb(C,LAM,k2)
                if c2 is not None: break
        C=c2
    # direction: +1 = toward the other side ... we store dir of 'toward counter' as -1
    tow = -1 if side=='L' else 1
    start=(q,h,C,O)
    seen={start}; par={start:None}; dq=deque([start]); halts=[]; fails=[]
    while dq:
        if len(seen)>maxstates: return dict(result='too many states',states=len(seen))
        q,h,C,O=dq.popleft()
        tr=T[(q,h)]
        if tr is None: halts.append((q,h,C,O)); 
        if tr is None:
            if len(halts)>3: break
            continue
        w,d,q2=tr
        succ=[]
        tags={}
        tag=lambda s: tags.get(s,'')
        if d==tow:     # move toward the counter side
            if C:
                succ.append((q2,C[0],C[1:],(w,)+O))
            elif q2==f:
                s_=(b,w,(),O); succ.append(s_); tags[s_]='VISIT'
            else:
                for L in LAM:
                    s_=(q2,L[0],L[1:],(w,)+O); succ.append(s_); tags[s_]='READ '+''.join(map(str,L))
        else:
            NC=(w,)+C
            if len(NC)>K:
                a=absorb(NC,LAM,K)
                if a is None:
                    if len(NC)>KMAX: fails.append(('absorb',q,h,C,O)); break
                else: NC=a
            if O: succ.append((q2,O[0],NC,strip(O[1:])))
            else: succ.append((q2,0,NC,()))
        for s in succ:
            if len(s[3])>M: fails.append(('other side too long',)); dq.clear(); break
            if s not in seen: seen.add(s); par[s]=((q,h,C,O),tag(s)); dq.append(s)
    res=dict(states=len(seen),halts=len(halts),fails=fails[:2],start=start)
    res['result']='CLOSED, no halt' if not halts and not fails else ('halt reachable in abstraction' if halts else 'failed')
    if halts:
        res['halt_example']=halts[0]; path=[]; x=halts[0]
        while par.get(x): pr,tg=par[x]; path.append((tg,x)); x=pr
        res['path']=path[::-1]
    return res

if __name__=='__main__':
    tm,side,F,B,letters=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4],sys.argv[5].split(',')
    K=int(sys.argv[6]) if len(sys.argv)>6 else 12
    KMAX=int(sys.argv[7]) if len(sys.argv)>7 else 40
    print(explore(tm,side,F,B,letters,K=K,KMAX=KMAX))
