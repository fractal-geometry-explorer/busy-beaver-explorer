"""Exact RLE simulator for 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA with run crossing and the Lean-proved sweep rule
L (00)^(a+2) (11)^(b+3) A> 0  ->  L (00)^a 1^(2b+12) A> 0  (lean/Sweep.lean) applied t times at once."""
import sys
T={('A',0):(1,1,'B'),('A',1):(1,1,'A'),('B',0):(1,-1,'C'),('B',1):(0,1,'B'),('C',0):(1,-1,'D'),('C',1):(0,-1,'B'),
   ('D',0):(1,1,'A'),('D',1):(0,-1,'E'),('E',1):(1,-1,'F'),('F',0):(1,-1,'B'),('F',1):(0,-1,'A')}
# tape: left list of [sym,n] (nearest head last), head symbol, right list (nearest head last). Blank beyond.
def push(st,s,n):
    if n<=0: return
    if st and st[-1][0]==s: st[-1][1]+=n
    else: st.append([s,n])
def pop(st):
    if not st: return 0
    st[-1][1]-=1; s=st[-1][0]
    if st[-1][1]==0: st.pop()
    return s
def run(L,R,q,head,maxmacro=10**8,stop=None):
    steps=0; macros=0; sweeps=0
    while macros<maxmacro:
        macros+=1
        if stop and stop(L,head,R,q): return ('stop',L,head,R,q,steps,sweeps)
        if (q,head) not in T: return ('HALT',L,head,R,q,steps,sweeps)
        # sweep rule
        if q=='A' and head==0 and not R and len(L)>=2 and L[-1][0]==1 and L[-2][0]==0:
            O=L[-1][1]; Z=L[-2][1]; E=Z-(Z%2)
            if O%2==0 and O>=6 and E>=4:
                t=(E-4)//4+1
                L[-2][1]-=4*t; L[-1][1]+=6*t; sweeps+=t
                if L[-2][1]==0:
                    L.pop(-2)
                    if len(L)>=2 and L[-2][0]==1: L[-2][1]+=L[-1][1]; L.pop()
                # step count: sum over sweeps of 10b+38, b=(O/2-3)+3i
                b0=O//2-3; steps+=10*(t*b0+3*t*(t-1)//2)+38*t
                continue
        # conversion cycle 1^4 C>0 1 -> 1^2 C>0 1^3 (8 steps; finite-window check in m2cyc.py)
        if q=='C' and head==0 and L and L[-1][0]==1 and L[-1][1]>=4 and R and R[-1][0]==1:
            t=(L[-1][1]-4)//2+1; L[-1][1]-=2*t; R[-1][1]+=2*t; steps+=8*t
            continue
        w,d,q2=T[(q,head)]
        # run crossing: same state, same symbol ahead repeated
        src=R if d>0 else L; dst=L if d>0 else R
        if q2==q and src and src[-1][0]==head:
            n=src[-1][1]; src.pop()
            push(dst,w,n+1); head=pop(src); steps+=n+1; continue
        push(dst,w,1); head=pop(src); q=q2; steps+=1
    return ('fuel',L,head,R,q,steps,sweeps)
def from_str(P,z):
    L=[]
    for c in P: push(L,int(c),1)
    push(L,0,z)
    return L
def phase_stop(L,head,R,q):
    return q=='B' and head==0 and not R and L and L[-1][0]==0 and L[-1][1]>=7
