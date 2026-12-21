# measure tick costs: steps between consecutive canonical tick starts vs carry lengths
from tm import *
import sys
N0=int(sys.argv[1]);N=int(sys.argv[2]);W0=int(sys.argv[3])
tape={};h=0;s=0;lo=hi=0;last=None
dig={'1111':'1','1010':'0','1011':'<','1110':'>'}
def Lval():
    L=''.join(str(tape.get(i,0)) for i in range(lo,W0))
    return L
def Wstr():
    c=''.join(str(tape.get(i,0)) for i in range(W0+1,hi+1))
    return ''.join(dig.get(c[i:i+4],'?') for i in range(0,len(c),4))
from collections import Counter
res=Counter()
for k in range(1,N+1):
    w,d,ns=T[(s,tape.get(h,0))]
    tape[h]=w;h+=d;s=ns;lo=min(lo,h);hi=max(hi,h)
    if k>=N0 and h==W0 and s==0:
        L=Lval();Ws=Wstr()
        if last:
            k0,L0,W_0=last
            # carry in L: trailing ones in digits
            ds=L0[2:-6];digs=[ds[i:i+4] for i in range(0,len(ds),4)]
            cl=0
            for x in reversed(digs):
                if x=='0001': cl+=1
                else: break
            ovf = cl==len(digs)
            # W path: tokens until first 0 digit
            p=''
            for ch in W_0:
                if ch=='0': break
                p+=ch
            res[(cl,ovf,p,k-k0)]+=1
        last=(k,L,Ws)
for key,c in sorted(res.items()): print(key,c)
