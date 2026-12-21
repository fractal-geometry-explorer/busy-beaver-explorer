import sys,pickle,collections
sys.path.insert(0,'/home/user/eqv/rp')
from rpr import *
import rp
from math import gcd
def cells_lr(b):
    if isinstance(b,Region):
        out=[]
        for x,c in b.ents: out.extend(cells_lr(x)*c)
        return out
    return list(b.t)
def stack_to_blocks(st,side,k,BIG=10**5):
    """st: stack entries (bottom..top). Produce block stack for rp.Sim: blocks are left-to-right tuples of k cells.
    We stream cells from the head outward (near-to-far) and cut into k-blocks; block content stored left-to-right."""
    out=[]  # near-to-far list of [block,count]
    buf=[]
    def emit(cells_nf,n=1):
        blk=tuple(cells_nf) if side==1 else tuple(reversed(cells_nf))
        if out and out[-1][0]==blk: out[-1][1]+=n
        else: out.append([blk,n])
    for b,c in reversed(st):   # near to far
        w=cells_lr(b); w=w if side==1 else w[::-1]   # near-to-far cells
        if len(w)*c<=BIG:
            for x in w*c:
                buf.append(x)
                if len(buf)==k: emit(buf); buf=[]
        else:
            L=len(w); per=L*k//gcd(L,k)
            if per//k!=1: raise ValueError('multi-block period %d for word len %d count ~1e%d'%(per//k,L,len(str(c))-1))
            # fill buffer to a block boundary
            pos=0; tot=L*c
            while buf:
                buf.append(w[pos%L]); pos+=1
                if len(buf)==k: emit(buf); buf=[]
            # now full blocks starting at phase pos%L
            nblocks=(tot-pos)//k
            blk=[w[(pos+i)%L] for i in range(k)]
            emit(blk,nblocks); pos+=nblocks*k
            while pos<tot:
                buf.append(w[pos%L]); pos+=1
                if len(buf)==k: emit(buf); buf=[]
    if buf:
        buf+=[0]*(k-len(buf)); emit(buf)
    return out[::-1]   # bottom..top
if __name__=='__main__':
    L,R,q,d,r=pickle.load(open(sys.argv[1],'rb')); k=int(sys.argv[2])
    try:
        bl=stack_to_blocks(L,0,k); br=stack_to_blocks(R,1,k)
        print('ok',len(bl),len(br),'state',chr(65+q),d)
    except ValueError as e: print('fail',e)
    big=collections.Counter((len(cells_lr(b)) if not isinstance(b,Region) else -1) for b,c in L+R if isinstance(c,int) and c>10**5)
    print(big)
