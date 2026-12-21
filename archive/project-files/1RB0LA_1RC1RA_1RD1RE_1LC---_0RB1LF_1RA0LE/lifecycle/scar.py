# Candidate invariant "no charged gap directly left of an interior lone 1" on the real run, and its one-step failures
import sys, random
from sym import step, Halt, Odd
from collections import Counter
def scars(R):
    out=[]
    for i,(k,z) in enumerate(R):
        if k==1 and z is not None: out.append(i)
    return out
def viol(cfg):
    typ,L,c,g,R=cfg
    for i in scars(R):
        if i==0:
            # gap before the scar is the head gap (D) or nothing (S at the scar)
            if typ=='D' and g is not None and g%4==1: return 'head-gap-charged-before-scar'
        else:
            z=R[i-1][1]
            if z%4==0: return 'charged-gap-before-scar z=%d'%z
    return None
if __name__=='__main__':
    sys.path.insert(0,'../parity-law/tokens'); import macro
    cells=[0]*200; h=100
    cells,h,kind,k0=macro.run_to_next(cells,h,0)
    cfg=macro.from_tape(cells,h,kind); steps=k0
    T=int(float(sys.argv[1])); cnt=Counter()
    from charge import init  # not used
    n=0
    while steps<T:
        v=viol(cfg)
        if v: cnt[v]+=1
        if any(k==1 and z is not None for k,z in cfg[4]): cnt['scar-present']+=1
        nxt,r=step(cfg)
        # cost
        typ,L,c,g,R=cfg
        steps+= {'Dodd':c+5,'Deven':c+9+(L[-1] if L else 0)}.get(r, 30)
        cfg=nxt; n+=1
    print(n,cnt)
