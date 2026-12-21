"""rightsim: the right side of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC as a counter driven by excursions.
Region R_n = cells e .. e+n-1. Every excursion enters cell e from the left in state QIN and ends when the head
leaves to cell e-1.  E(n, node): apply whole excursions until one leaves R_n on the right; returns
(excursions completed, steps, node, state on leaving).  O(n, node, side, q): one pass entering from side until
the head leaves R_n.  Both memoised; contents hash-consed (node = (n, sub, bit)).
usage: python3 rightsim.py STATE e LAST [QIN]   (region e..LAST; reports when an excursion first passes LAST)
"""
import sys, threading
W=[[1,1],[1,1],[1,0],[1,0],[0,1],[0,0]]; MV=[[1,-1],[-1,1],[-1,-1],[-1,1],[1,1],[0,1]]; NQ=[[1,2],[0,3],[0,0],[3,4],[5,1],[-1,2]]
nodes=[]; nidx={}
def mk(n,sub,bit):
    k=(n,sub,bit); i=nidx.get(k)
    if i is None: i=len(nodes); nodes.append(k); nidx[k]=i
    return i
class Halt(Exception):
    def __init__(s,info): s.info=info
OM={}; EM={}
def O(node, side, q):
    # side 0: enter at the left edge, 1: at the right edge. returns (exit side, q, node, steps)
    key=(node,side,q); r=OM.get(key)
    if r is not None: return r
    n,sub,bit=nodes[node]
    if n==1:
        if NQ[q][bit]<0: raise Halt(('cell', n, q))
        r=(1 if MV[q][bit]>0 else 0, NQ[q][bit], mk(1,sub,W[q][bit]), 1)
        OM[key]=r; return r
    steps=0; onx = (side==1)
    while True:
        if onx:
            if NQ[q][bit]<0: raise Halt(('cell', n, q))
            d=MV[q][bit]; bit2=W[q][bit]; q=NQ[q][bit]; bit=bit2; steps+=1
            if d>0: r=(1,q,mk(n,sub,bit),steps); break
            s2,q,sub,st=O(sub,1,q); steps+=st
            if s2==0: r=(0,q,mk(n,sub,bit),steps); break
        else:
            s2,q,sub,st=O(sub,0,q); steps+=st
            if s2==0: r=(0,q,mk(n,sub,bit),steps); break
            onx=True
    OM[key]=r; return r
def E(node, qin):
    # whole excursions from the left (state qin) until one leaves on the right: (count, steps, node, q)
    key=(node,qin); r=EM.get(key)
    if r is not None: return r
    n,sub,bit=nodes[node]
    if n==1:
        if NQ[qin][bit]<0: raise Halt(('cell1', qin))
        cnt=0; steps=0
        while True:
            if NQ[qin][bit]<0: raise Halt(('cell1', qin))
            d=MV[qin][bit]; q=NQ[qin][bit]; bit=W[qin][bit]; steps+=1
            if d>0: r=(cnt,steps,mk(1,0,bit),q); EM[key]=r; return r
            if q!=QRET: raise RuntimeError('cell-1 excursion returned in %s' % 'ABCDEF'[q])
            cnt+=1
    cnt=0; steps=0
    while True:
        c,st,sub,q=E(sub,qin); cnt+=c; steps+=st
        # head on x (cell n) in state q, mid-excursion
        while True:
            if NQ[q][bit]<0: raise Halt(('x', n, q, cnt))
            d=MV[q][bit]; bit2=W[q][bit]; q=NQ[q][bit]; bit=bit2; steps+=1
            if d>0:
                r=(cnt,steps,mk(n,sub,bit),q); EM[key]=r; return r
            s2,q,sub,st=O(sub,1,q); steps+=st
            if s2==0: break
        if q!=QRET: raise RuntimeError('excursion returned in %s, not %s, after %d' % ('ABCDEF'[q], 'ABCDEF'[QRET], cnt))
        cnt+=1
        # an excursion ended; continue with the next ones
QRET=0
def main():
    global QRET
    f=sys.argv[1]; e=int(sys.argv[2]); last=int(sys.argv[3]); qin='ABCDEF'.index(sys.argv[4]) if len(sys.argv)>4 else 1
    QRET='ABCDEF'.index(sys.argv[5]) if len(sys.argv)>5 else 0
    T=set()
    for l in open(f):
        if l.startswith('tape '): T=set(map(int,l.split()[2:]))
    node=mk(1,0,1 if e in T else 0)
    for x in range(e+1,last+1): node=mk(x-e+1,node,1 if x in T else 0)
    import time; t0=time.time()
    try:
        c,st,node,q=E(node,qin)
        print('excursions before one passes cell %d: %d (~2^%.2f), steps %d (~10^%d), leaves in %s' % (last, c, c.bit_length(), st, len(str(st))-1, 'ABCDEF'[q]))
    except Halt as h:
        print('HALT', h.info)
    print('memo O %d E %d nodes %d, %.1fs' % (len(OM), len(EM), len(nodes), time.time()-t0))
sys.setrecursionlimit(1000000); threading.stack_size(1<<29)
th=threading.Thread(target=main); th.start(); th.join()
