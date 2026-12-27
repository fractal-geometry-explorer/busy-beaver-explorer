#!/usr/bin/env python3
"""A store that drains the tail by 27 copies, checked on the raw machine.

A far pass in mode F is made by putting '2 .' in front of the tape, one in mode O by '2 . 5', so every sequence of
F and O passes comes from a real store. PASSES was found by c/drain.cpp (90 200000 2 400), first pass first.

    python3 drain.py
"""
from weights import Tape, region_end

PASSES = 'OOFFOOFFFOOOOFFFOOFFOOFOFOOFOFOOOFFFOOFFFFOFOFOFFFOFOFFFFFOOOFOOOOOFFF'


def store(h):   # h: list of 'F'/'O', first pass first
    t=[6,6,6]
    for x in h: t=([2,0] if x=='F' else [2,0,5])+t
    return [8]+t
def raw(runs,n,maxs=10**7):
    # raw machine: runs separated by single 0s, empty run = 00, n tail copies, head as after a turn at the right end (state C walking left)
    cells=[]
    for r in runs+[1]*n: cells+= [1]*r+[0]
    H=50; t=[0]*H+cells+[0]*4000
    TM={'A':((1,1,'B'),(1,-1,'D')),'B':((0,-1,'C'),(0,1,'A')),'C':((1,1,'A'),(1,-1,'C')),'D':((1,1,'E'),(0,-1,'C')),'E':(None,(1,1,'F')),'F':((0,1,'D'),(0,1,'B'))}
    # place B just after the last copy's separator: B0 -> 0LC starts the return
    h=H+len(cells)-1; s='B'; right=h
    lo=n
    for i in range(maxs):
        x=TM[s][t[h]]
        if x is None: return 'HALT',i,lo
        t[h],d,s=x[0],x[1],x[2]; h+=d
        if h>right: right=h
        if s=='C' and d<0 and h>=right-3:      # turn near the right end: measure the tail
            r=right
            while r>H and not(t[r]==0 and t[r-1]==1): r-=1
            c=0
            while t[r]==0 and t[r-1]==1 and t[r-2]==0: c+=1; r-=2
            lo=min(lo,c)
            if c>n+40: return 'grew',i,lo
    return 'end',i,lo


if __name__ == '__main__':
    s = store(PASSES)
    print(len(PASSES), 'passes, store of', len(s), 'runs:', ' '.join(str(x) if x else '.' for x in s))
    for n in (60, 30, 28, 27, 26, 20):
        T = Tape(1)
        t, lo = s+[1]*n, n
        for _ in range(4000):
            z = T.one_pass(t)
            if z is None or z == 'halt':
                break
            t = z[0]
            lo = min(lo, len(t)-region_end(t))
        print('tail', n, '| run model: lowest', lo, 'halts' if z == 'halt' else 'survives', '| raw machine:', raw(s, n))
