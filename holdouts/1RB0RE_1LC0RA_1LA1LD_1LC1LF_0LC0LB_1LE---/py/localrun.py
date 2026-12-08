"""The checked window simulator `TM.MR.lrun` (tools/lean/TM/MacroRun.lean) in Python, and a survey of local runs.

usage: python3 localrun.py   (half a minute: every tail of up to 6 blocks of 0..5, each m, run locally; exits and steps)
"""
import sys, itertools, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phases import T, tail_cells
def lrun(fuel,l,r,q):
    """l: left cells nearest first, r: cells from head. Returns ('exR',n,l,q) | ('exL',n,r,q) | ('halt',n) | None"""
    l=list(l); r=list(r); n=0
    # use index-based for speed: represent as l stack (end = nearest), r stack reversed (end = head)
    L=l[::-1]; R=r[::-1]
    while True:
        if not R: return ('exR',n,L[::-1],q)
        if n>=fuel: return None
        a=R[-1]
        tr=T[(q,a)]
        if tr is None: return ('halt',n)
        w,d,s=tr; n+=1
        if d==1:
            R.pop(); L.append(w)
        else:
            R[-1]=w
            if not L: return ('exL',n,R[::-1],s)
            R.append(L.pop())
        q=s
def local(m,tl,W=4,P=None,fuel=10**6):
    X=[1]*m+tail_cells(tl)
    if P is None: P=len(X)+40
    r=X+[0]*P
    l=[1,0]*W
    return lrun(fuel,l,r,1)   # state B on X's first cell
if __name__=='__main__':
    from collections import Counter
    ex=Counter(); worst=0
    for L in range(0,7):
        for tl in itertools.product(range(0,6),repeat=L):
            if tl and tl[-1]==0: continue
            for m in (0,1,2):
                res=local(m,list(tl))
                if res is None: print('fuel',m,tl); continue
                if res[0]=='exL':
                    ex[(res[3],tuple(res[2][:6]))]+=1; worst=max(worst,res[1])
                else: ex[res[0]]+=1
    for k,v in sorted(ex.items(),key=str): print(k,v)
    print('max steps',worst)
