"""Check the trip table of 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC against the raw machine.

`c/list_acc.c` with VERBOSE 1 prints the list before and after every trip that is not a drain step; those trips are
run on the raw machine.  This script applies the rules of the README ("The whole trip table": overflow, merge,
rebuild, merge-overflow; `step` below, which also does the drain step) to each list before and compares.

usage: ./list_acc 3e7 1 | python3 table_check.py
"""
import re
import sys
from collections import Counter
def P(line):
    m=re.search(r"a0=(\d+) \[(.*)\]",line)
    return int(m.group(1)),[[int(x.split(":")[0]),int(x.split(":")[1])] for x in m.group(2).split()]
def trim(L):
    L=[list(x) for x in L]
    while L and L[-1][1]==0: L.pop()
    return L
def drain_at(L,i,flip):
    if i is None or L[i][1]<1: return False
    if flip:
        for j in range(i): L[j][0]=1
    L[i][0]=0;L[i][1]-=1;return True
def step(a0,L):
    L=[list(x) for x in L]
    i=next((j for j,x in enumerate(L) if x[0]==1),None)
    lim=i if i is not None else len(L)
    e=next((j for j in range(lim) if L[j][1]==0),None)
    if e is None:
        if i is None:
            if not L: return "overflow",2,[[1,a0+1]]
            new=[[1,a0+1],[0,L[0][1]-1]]+[[1,x[1]] for x in L[1:]]+[[1,1]]
            return "overflow",2,trim(new)
        if L[i][1]<1: return None
        drain_at(L,i,True);return "drain",a0+2,trim(L)
    if e+1<len(L) and L[e+1][0]==1:
        if e==0: return None
        new=[[1,x[1]] for x in L[:e-1]]+[[1,L[e-1][1]+L[e+1][1]]]+L[e+2:]
        return "merge",a0+2,trim(new)
    # rebuild
    rest=L[e+1:]
    r=next((j for j,x in enumerate(rest) if x[0]==1),None)
    if r is not None:
        if rest[r][1]<1 or any(x[1]==0 for x in rest[:r]): return None
        for j in range(1,r): rest[j][0]=1
        rest[r][0]=0;rest[r][1]-=1
    else:
        if e==0 or any(x[1]==0 for x in rest): return None
        new=[[1,x[1]] for x in L[:e-1]]+[[1,L[e-1][1]+rest[0][1]]]+[[1,x[1]] for x in rest[1:]]+[[1,1]]
        return "merge-overflow",a0+2,trim(new)
    pre=L[:e]
    if e==0: new=[[1,a0],[0,1]]+rest
    elif e==1:
        if pre[0][1]<2: return None
        new=[[1,a0+1],[0,pre[0][1]-2],[1,2]]+rest
    else:
        if pre[0][1]<1 or pre[-1][1]<2: return None
        new=[[1,a0+1],[0,pre[0][1]-1]]+[[1,x[1]] for x in pre[1:-1]]+[[1,pre[-1][1]-1],[1,2]]+rest
    return "rebuild",2,trim(new)
if __name__=="__main__":
    lines=sys.stdin.read().split("\n");C=Counter();shown=0
    for a,b in zip(lines,lines[1:]):
        if a[:3] in("EXC","OVF") and b.startswith("  ->"):
            a0,L=P(a);b0,M=P(b);r=step(a0,L)
            if r is None: C["norule"]+=1;key="norule"
            elif (r[1],r[2])==(b0,trim(M)): C[r[0]]+=1;continue
            else: C["FAIL "+r[0]]+=1;key=r[0]
            if shown<14: shown+=1;print(key,a.strip()[:150],"\n     ",b.strip()[:150],"\n   got",r and (r[1],r[2][:8]))
    print(C)
