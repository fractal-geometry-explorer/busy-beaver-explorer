from symsim import *
def tokenize(t,pmax=40,minrep=3,minlen=12):
    segs=[];i=0;L=len(t);lit=[]
    while i<L:
        best=None
        for p in range(1,pmax+1):
            if i+2*p>L: break
            j=i+p
            while j<L and t[j]==t[j-p]: j+=1
            n=(j-i)//p
            if n>=minrep and n*p>=minlen and (best is None or n*p>best[0]*best[1]): best=(n,p)
        if best:
            n,p=best
            if lit: segs.append(['L',''.join(lit)]); lit=[]
            segs.append(['B',t[i:i+p],Lin(n)]); i+=n*p
        else: lit.append(t[i]); i+=1
    if lit: segs.append(['L',''.join(lit)])
    return segs
def load(M,tape,pos,state,**kw):
    """tape string, head index pos, state letter"""
    left=tokenize(tape[:pos]); right=tokenize(tape[pos+1:])
    segs=[['B','0',INF]]+left+[['L',tape[pos]]]+right+[['B','0',INF]]
    si=1+len(left)
    return Sim(parse(M),segs,si,0,'ABCDEF'.index(state),**kw)
