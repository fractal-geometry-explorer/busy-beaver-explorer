import sys
import fast
from fast import *
from collections import Counter
CTX=Counter(); N=int(sys.argv[1])
def proc(w,k):
    o=[]
    while k>0:
        l=None
        for L in range(1,min(fast.MAXL,len(w))+1):
            r=fast.seg(w[:L])
            if isinstance(r,tuple): l=w[:L]; break
            if r=='HALT': raise Exception('HALT')
        if l is None:
            o.append(blankcalls(w,k)); return ''.join(o)
        g=fast.gear(l); rest=w[len(l):]
        if g is not None:
            ph,ps,st=g; n=len(ph); turns,rem=divmod(k,n)
            j=turns*sum(ps)+sum(ps[:rem]); o.append(ph[rem]); w=rest; k=j
        else:
            # classify family and the 4 cells after
            fam = l[:4] if len(l)>1 else 'z'
            CTX[(fam, rest[:4], min(k,3))]+=1
            l2,j,s0=fast.seg(l)
            w=l2+proc(rest,j); k-=1
    o.append(w); return ''.join(o)
w=''
for rnd in range(N): w='10'+proc(w,1).rstrip('0')
for k,v in sorted(CTX.items()): 
    if k[0]!='z': print(k,v)
print('z contexts:',sorted((k[1],k[2],v) for k,v in CTX.items() if k[0]=='z'))
