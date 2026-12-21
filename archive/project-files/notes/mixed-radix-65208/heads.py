import sys; sys.path.insert(0,'/tmp/mr')
from sim import *
from collections import Counter
st=['>',[1],[]];t=1;N=int(sys.argv[1]);K=int(sys.argv[2])
C=Counter();CL=Counter()
while t<N:
    if st[0]=='>':
        C[''.join(str(pk(st[2],i)) for i in range(K))]+=1
    else:
        CL[''.join(str(pk(st[1],i)) for i in range(K))+'|'+str(pk(st[2],0))]+=1
    k,s=step(st);t+=s
for k,v in sorted(C.items()): print('>R',k,v)
for k,v in sorted(CL.items()): print('<L',k,v)
