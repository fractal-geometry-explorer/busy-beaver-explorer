# record sweep-phase checkpoints: head at new max position, state D/B, just right of a separator consumption
import sys,re,random
sys.path.insert(0,'/home/user/work')
from sim3 import parse
from bits import enc
from turns import comp
M2="1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
T=parse(M2)
def sweep(bl):
    w=enc(bl); tape=[int(c) for c in w]+[0]*50; h=0;q='E';n=0;mx=0
    # separator start positions in original: after block i
    seps=[];pos=2+2*bl[0]
    for x in bl[1:]:
        seps.append(pos); pos+=3+2*x
    end=pos
    cps=[]; nexts=0
    while True:
        s=tape[h]; t=T[(q,s)]
        if t is None: return cps,('HALT',n)
        wr,d,q2=t; tape[h]=wr; h+=d; n+=1; q=q2
        if h>mx:
            mx=h
            # checkpoint when head reaches right after a separator's first char? record when h==seps[k]+?
            if nexts<len(seps) and h==seps[nexts]+3:
                cps.append((n,q,''.join(map(str,tape[:h])),h)); nexts+=1
        if h>=end+1: cps.append((n,q,''.join(map(str,tape[:h])),h)); return cps,('R',q)
if __name__=='__main__':
    bl=list(map(int,sys.argv[1:]))
    cps,e=sweep(bl)
    for n,q,l,h in cps: print(n,q,comp(l))
    print(e)
