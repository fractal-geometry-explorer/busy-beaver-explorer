import sys, itertools
from sim import *
from parse import *
def rle(toks):
    out=[]
    for k,g in itertools.groupby(toks):
        n=len(list(g)); out.append(k if n==1 else f'{k}^{n}')
    return ' '.join(out)
if __name__=='__main__':
    li=int(sys.argv[1])
    tape,p,s,lo,hi=load(li)
    r,toks=lparse_tokens(tape,lo,p-2,0)
    print(li,'rem',r,'end',s_of(tape,lo,lo+r-1)); print(rle(toks))
