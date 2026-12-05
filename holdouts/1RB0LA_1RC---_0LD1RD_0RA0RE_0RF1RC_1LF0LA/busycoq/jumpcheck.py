"""Replays each jump of jumpsim.py by plain simulation and checks the tapes agree.
Usage: jumpcheck.py TM NJUMPS"""
import sys, copy, os
NJ=int(sys.argv[2]); sys.argv=["acc.py",sys.argv[1],"0"]
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'jumpsim.py')).read().split('lastn = -1')[0]
exec(src)
import itertools
def snap(): return (copy.deepcopy(L),h,s,copy.deepcopy(R))
def norm(st):
    # drop trailing-to-infinity zeros at bottom
    st=[list(x) for x in st]
    while st and st[0][0]==0: st.pop(0)
    return st
def step1():
    global h,s,steps
    w,d,nq=T[(s,h)]
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
nj=0; i=0
while nj<NJ:
    i+=1
    if s==2 and h==0:
        S0=snap()
        if try_jump():
            tgt=(norm(L),h,s,norm(R)); 
            L[:],R[:]=S0[0],S0[3]; h,s=S0[1],S0[2]
            # direct
            for t in range(10**7):
                step1()
                if s==2 and (norm(L),h,s,norm(R))==tgt: break
            else:
                print('MISMATCH at jump',nj); sys.exit()
            nj+=1; print('jump',nj,'ok after',t+1,'steps; n=',len(parse_rect()[0])+1); continue
    step1()
