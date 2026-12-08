import sys; import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from counter import next_special, fast_forward, value
from absm import step, normalize
def split(it):
    j=len(it)
    while j>0 and isinstance(it[j-1],tuple) and len(it[j-1])==3: j-=1
    return it[:j], it[j:]
def fstep(it,a,b):
    """advance to just after the next special sweep; returns (it,a,b,rule,nsweeps)"""
    top,seg=split(it); ds=seg[::-1]; n=0
    if ds:
        X=value(ds); j,why=next_special(ds,X); K=j-1
        if K>0:
            ds,a,b,_=fast_forward(ds,a,b,X,K); n+=K
            it=top+ds[::-1]
    it,a,b,r=step(it,a,b)
    return it,a,b,r,n+1

def fstep_fb(it,a,b):
    """like fstep, but falls back to the exact RLE oracle for an unmodelled special sweep"""
    from absrle import oracle
    from tparse import parse_tokens
    top,seg=split(it); ds=seg[::-1]; n=0
    if ds:
        X=value(ds); j,why=next_special(ds,X); K=j-1
        if K>0:
            ds,a,b,_=fast_forward(ds,a,b,X,K); n+=K
            it=top+ds[::-1]
    try:
        it2,a2,b2,r=step(it,a,b)
        return it2,a2,b2,r,n+1
    except NotImplementedError as e:
        res=oracle(it,a,b)
        if res=='HALT': raise RuntimeError('ORACLE HALT')
        p=parse_tokens(res)
        if p is None: raise RuntimeError('oracle result unparseable')
        it2,a2,b2=normalize(*p)
        return it2,a2,b2,'oracle:'+str(e)[:25],n+1
