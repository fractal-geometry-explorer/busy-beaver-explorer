# V3 = 1RB1RA_1LC0RD_1LD1LB_1LF0LE_0LB1LE_0RA--- (normalized form of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF).
# Check the restated forms of the four T3 rules that pass through E1, on many parameters and random right tails.
import random
from tr import *
V=mk('1RB1RA_1LC0RD_1LD1LB_1LF0LE_0LB1LE_0RA---')
def J(right): return '[C:X]'+''.join(map(str,[1,0,0]+right))+'Y'
random.seed(1); bad=0; cnt=0
def tails():
    yield []
    for _ in range(6): yield sum((D(random.randrange(6)) for _ in range(random.randrange(1,4))),[])
for t in tails():
    for n in range(25):
        cnt+=1; r=run(V,CfgL([0,0,1,1,0,1],D(n)+t))
        if r[2]!=J(D(n+1)+[1,0]+t): bad+=1; print('collision',n,t,r[:3])
        cnt+=1; r=run(V,CfgL([1,0]*(1+n)+[0,1]+S(0),t))
        if r[2]!=J(D(n)+[1,0]+t): bad+=1; print('finishP',n,t,r[:3])
        cnt+=1; r=run(V,CfgR([],[1,0]+D(0)+[1]+[1,1]*n+[0]+t))
        if r[2]!=J(D(n+1)+[1,0,1]+t): bad+=1; print('defect0',n,t,r[:3])
    cnt+=1; r=run(V,CfgR([],[1,0]+D(0)+D(0)+t))
    if r[2]!=J(D(1)+[1,0,1,0]+t): bad+=1; print('collide',t,r[:3])
print('V3 restated rules: %d instances, %d mismatches'%(cnt,bad))
