"""Cycle-level particle model of T1 = 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE (rightward state F).
Tape at a sweep start = list of blocks 1^k 0, background runs (k=3) coded as negative counts.
One cycle = independent local updates of clusters (maximal runs of non-background blocks separated by >=1 D),
computed by simulating the real machine on the cluster with padding, memoized."""
import sys
W={(0,0):(1,1,1),(0,1):(0,1,4),(1,0):(1,-1,2),(1,1):None,(2,0):(0,1,0),(2,1):(0,-1,3),(3,0):(1,-1,2),(3,1):(1,-1,3),(4,0):(1,1,5),(4,1):(0,-1,0),(5,0):(1,1,2),(5,1):(1,1,4)}
PAD=2
class Halt(Exception): pass
def cells_of(blocks):
    c=[]
    for b in blocks:
        if b<0: c+=[1,1,1,0]*(-b)
        else: c+=[1]*b+[0]
    return c
def parse(cells):
    """cells start at the gadget's first cell; returns block list (trailing partial run of 1s is an error)"""
    out=[];k=0
    for x in cells:
        if x: k+=1; continue
        if k==3:
            if out and out[-1]<0: out[-1]-=1
            else: out.append(-1)
        else: out.append(k)
        k=0
    assert k==0, "trailing ones"
    return out
def runcycle(cells, limit_right=None, maxsteps=10**7):
    """head at sweep start: F on cell 1 (cell 0 = gadget's first 1); blank to the left. run to the next sweep start."""
    off=50; t=[0]*off+list(cells)+[0]*50; p=off+1; s=5; n=0; maxp=p
    while True:
        x=t[p]; tr=W[(s,x)]
        if tr is None: raise Halt()
        t[p]=tr[0]; p+=tr[1]; s=tr[2]; n+=1
        if p>maxp: maxp=p
        if p+3>=len(t): t+=[0]*50
        if p<3: t=[0]*50+t; p+=50; off+=50
        if s==5 and t[p-1]==1 and not any(t[:p-1]) and n>0:
            break
        if n>maxsteps: raise Exception("too long")
    lo=p-1
    # trim right zeros
    hi=len(t)
    while hi>0 and t[hi-1]==0: hi-=1
    return t[lo:hi]+[0], n, (lo-off), maxp-off
MEMO={}
def local(role, cl):
    key=(role,cl)
    if key in MEMO: return MEMO[key]
    if role=='mid':
        blocks=[4,-PAD]+list(cl)+[-PAD,2,-PAD]
    elif role=='gad':   # cluster starts with the gadget, no runner inside
        blocks=list(cl)+[-PAD,2,-PAD]
    elif role=='run':   # cluster holds the first runner (not the gadget); stuff right of it frozen
        blocks=[4,-PAD]+list(cl)+[-PAD]
    elif role=='gadrun':
        blocks=list(cl)+[-PAD]
    elif role=='end':   # last cluster, no runner: right end of the tape
        blocks=[4,-PAD]+list(cl)
    elif role=='gadend':
        blocks=list(cl)
    c=cells_of(blocks)
    out,n,shift,maxp=runcycle(c)
    res=(tuple(parse(out)),n,shift,maxp-len(c))
    MEMO[key]=res
    return res
def clusters(bl):
    """split block list into clusters: list of (gap_before, cluster tuple); first cluster contains the gadget"""
    res=[];cur=[];gap=0
    for b in bl:
        if b<0:
            if cur: res.append((gap,tuple(cur))); cur=[]
            gap=-b
        else:
            if not cur and res==[] and gap==0: pass
            cur.append(b)
    if cur: res.append((gap,tuple(cur)))
    return res
def isrunner(k): return k%2==0
if __name__=="__main__":
    pass
