# n-gram closed position set with a *marked blank*: cells the head has never visited are a third symbol '_' (read as
# 0).  Reports the abstract halting configurations that stay reachable: if every one of them has '_' next to the
# head, a halt can only happen at the edge of the visited tape.
# usage: python3 cpsmark.py MACHINE N
import sys
from coltree import parse
def cps(M,n,limit=2000000):
    T=parse(M);B='_'
    LG={(B,)*n};RG={(B,)*n};C={((B,)*n,0,B,(B,)*n)};todo=list(C);halts=set()
    changed=True
    while changed:
        changed=False
        todo=list(C)
        while todo:
            L,s,c,R=todo.pop()
            tr=T[(s,0 if c==B else int(c))]
            if tr is None: halts.add((L,s,c,R));continue
            w,d,ns=tr;w=str(w)
            if d==1:
                if L not in LG: LG.add(L);changed=True
                nL=L[1:]+(w,)
                for z in ('0','1',B):
                    nR=R[1:]+(z,)
                    if nR in RG or (R[-1]==B and z==B and all(x==B for x in nR)) :
                        k=(nL,ns,R[0],nR)
                        if k not in C: C.add(k);todo.append(k)
            else:
                if R not in RG: RG.add(R);changed=True
                nR=(w,)+R[:-1]
                for z in ('0','1',B):
                    nL=(z,)+L[:-1]
                    if nL in LG:
                        k=(nL,ns,L[-1],nR)
                        if k not in C: C.add(k);todo.append(k)
            if len(C)>limit: return None,None
    return C,halts
if __name__=='__main__':
    M=sys.argv[1];n=int(sys.argv[2])
    C,H=cps(M,n)
    if C is None: print('limit');sys.exit()
    print(len(C),'configs',len(H),'halting')
    for L,s,c,R in sorted(H): print(' ',''.join(L),'['+'ABCDEF'[s]+']',c,''.join(R))
