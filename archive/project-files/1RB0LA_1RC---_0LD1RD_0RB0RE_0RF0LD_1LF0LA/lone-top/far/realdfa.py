# real-run coverage of the FAR left DFA (same definition as far/my.cpp), along the jump simulation
import sys, js, sim
K=int(sys.argv[1]); CAP=int(sys.argv[2]); MODR=int(sys.argv[3]); BIGT=int(sys.argv[4]); N=int(float(sys.argv[5])); out=sys.argv[6]
J=1
BL,W1B,W1S,TR,W0,P1,P2,JUNK,DIG=0,1,2,3,4,5,6,99,500
import os
SMALLW=int(os.environ.get('SMALLW','64'))
junkset=set()
def Sd(S,t):
    big=t>=BIGT; sub=S%1000; wl=(S//1000)%100; post=S//100000
    mk=lambda sb,w,pp: sb+1000*w+100000*pp
    if sub==BL:
        if t==0: return mk(BL,0,0)
        if t==3: return mk(P1,0,0)
        if t>=2: return mk(W1B if big else W1S,t,0)
    elif sub==P1:
        if t==3: return mk(P2,0,0)
        if t==0: return mk(W0,3,0)
    elif sub==P2:
        if t>=2: return mk(W1B if big else W1S,t,0)
    elif sub==W1B:
        if t==2: return mk(TR,wl,0)
        if t==0: return mk(W0,wl,post)
    elif sub==W1S:
        if t==0: return mk(W0,wl,post)
        if t==2 and wl>=9: return mk(TR,wl,0)
    elif sub==TR:
        if t>=2: return mk(W1B if big else W1S,t,1)
    elif sub==W0:
        if t in (3,4): return mk(DIG,wl,post)
    elif DIG<=sub<DIG+200:
        x=sub-DIG; par=x%2
        if not big:
            if post and wl<SMALLW and not ((par==0 and t==2) or (par==1 and t==3)):
                junkset.add((S,t)); return mk(JUNK,0,0)
            return mk(DIG+(1-par)+2*(t if J>=1 else 0),wl,post)
    elif sub==JUNK: return S
    junkset.add((S,t))
    return mk(JUNK,0,0)
Z=(0,(),0)
def delta(st,b):
    S,w,p=st
    if b==1:
        return (S,w,p+1 if p<CAP+MODR-1 else CAP)
    t=p
    if S==0 and not w and t==0: return Z
    w=w+(t,)
    if len(w)>K: S=Sd(S,w[0]); w=w[1:]
    return (S,w,0)
def key(st):
    S,w,p=st
    return f"{S}|"+''.join(f"{t}," for t in w)+f"|{p}"
cache={}
def run_state(st,b,n):
    # state after n cells of b starting from st
    for i in range(n):
        st2=delta(st,b)
        if st2==st: return st
        st=st2
        if b==1 and i>CAP+2*MODR:
            # p cycles mod MODR now
            rem=(n-1-i)%MODR
            for _ in range(rem): st=delta(st,1)
            return st
    return st
prevL=[]; pref=[Z]
def left_state():
    global prevL,pref
    cur=[(a,c) for a,c in js.L]
    i=0
    n=min(len(cur),len(prevL))
    while i<n and cur[i]==prevL[i]: i+=1
    pref=pref[:i+1]
    st=pref[-1]
    for a,c in cur[i:]:
        st=run_state(st,a,c); pref.append(st)
    prevL=cur
    return st
real=set()
m=0
while m<N:
    m+=1
    ls=left_state()
    st=delta(ls,js.h)
    real.add((js.s,key(st)))
    real.add((js.s+8,key(ls)))
    if not js.R and js.h==0: real.add((js.s+16,key(ls)))
    t=js.T[(js.s,js.h)]
    if t is None: break
    w,d,nq=t
    if nq==js.s:
        src=js.R if d==1 else js.L
        run=src[-1][1] if (src and src[-1][0]==js.h) else 0
        if run<300 and src:
            dst=js.L if d==1 else js.R
            js.push(dst,w,1); js.h=js.pop1(src); continue
    r=sim.macro()
    if r=='halt': break
with open(out,'w') as f:
    for q,k in real: f.write(f"{q} {k}\n")
print('real',len(real),'junk',sorted(junkset)[:20])
