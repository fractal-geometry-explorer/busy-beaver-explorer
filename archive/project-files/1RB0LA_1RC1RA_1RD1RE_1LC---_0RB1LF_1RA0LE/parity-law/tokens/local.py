from macro import *
import sys
from collections import Counter
def diff(cfg,nxt):
    # number of left tokens consumed (from near end) and right tokens consumed (from head)
    L1,L2=cfg[1],nxt[1]; i=0
    while i<min(len(L1),len(L2)) and L1[i]==L2[i]: i+=1
    mL=len(L1)-i; pL=len(L2)-i
    R1,R2=cfg[4],nxt[4]; j=0
    while j<min(len(R1),len(R2)) and R1[-1-j]==R2[-1-j]: j+=1
    mR=len(R1)-j; pR=len(R2)-j
    return mL,pL,mR,pR
if __name__=='__main__':
    T=int(sys.argv[1])
    cells=[0]*200; h=100
    cells,h,kind,k=run_to_next(cells,h,0); tot=k
    cfg=from_tape(cells,h,kind)
    C=Counter(); ex={}
    while tot<T:
        cells,h,kind,k2=run_to_next(cells,h,3 if cfg[0]=='D' else 2)
        nxt=from_tape(cells,h,kind)
        d=diff(cfg,nxt); key=(cfg[0],nxt[0])+d
        C[key]+=1
        if key not in ex: ex[key]=(cfg,nxt)
        cfg=nxt; tot+=k2
    for key,v in sorted(C.items(),key=lambda x:-x[1]):
        a,b=ex[key]
        print(v,key)
