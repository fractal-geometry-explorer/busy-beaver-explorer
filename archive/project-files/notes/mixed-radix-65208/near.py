import sys; sys.path.insert(0,'/tmp/mr')
from sim import *
st=['>',[1],[]];t=1;N=int(sys.argv[1]);shown=0
from collections import Counter
C=Counter()
while t<N:
    if st[0]=='>' and ''.join(str(pk(st[2],i)) for i in range(8))=='10000101':
        r=''.join(str(pk(st[2],i)) for i in range(16)); l=''.join(str(pk(st[1],i)) for i in range(8))
        # follow 4 rules
        seq=[]
        for _ in range(6):
            k,s=step(st);t+=s;seq.append(k)
        C[(r,l,' '.join(seq))]+=1; continue
    k,s=step(st);t+=s
for k,v in C.most_common(10): print(v,k)
