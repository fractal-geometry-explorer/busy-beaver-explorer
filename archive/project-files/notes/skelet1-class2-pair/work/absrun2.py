import sys
from absrle import *
from absm import step
from pm3 import parse_items
from collections import Counter
def tostr(L): return ''.join(w*n for w,n in L)
def ctx(items,a,b):
    # describe blocker context: scan from LSB over passable 1-digits
    it=items; i=len(it)-1
    while i>=0 and it[i]!='M' and it[i][0]==1 and it[i][1]>=2 and it[i][2]>=1: i-=1
    def d(x):
        if x=='M': return 'M'
        k,u,v=x; return 'd%d(%s,%s)'%(k,'1' if u==1 else ('0' if u==0 else 'U'),'1' if v==1 else ('0' if v==0 else 'V'))
    return ' '.join(d(x) for x in it[max(0,i-2):i+1])+(' <TOP' if i<2 else '')
def run(st,N,maxlen=300000):
    c=Counter(); un=Counter(); ex={}
    for n in range(N):
        real=oracle(*st)
        if real=='HALT': print('HALT!!',fmtI(*st)); break
        try:
            out=step(*st)
            if real==toks(*out[:3]): c[out[3]]+=1; st=out[:3]; continue
            print('MISMATCH',out[3],fmtI(*st)); break
        except (NotImplementedError,AssertionError) as e:
            s=tostr(real)
            if len(s)>maxlen: print('too long at',n); break
            p=parse_items(s)
            if p is None: print('NOPARSE at',n,fmtI(*st)); break
            k=ctx(*st); un[k]+=1
            if k not in ex: ex[k]=(fmtI(*st),fmtI(*p))
            st=p
    return c,un,ex,st
if __name__=='__main__':
    c,un,ex,st=run((eval(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])),int(sys.argv[4]))
    print(c); print(un)
    for k,v in ex.items(): print(k,'\n   ',v[0],'\n -> ',v[1])
    print('final',fmtI(*st)[:400])
