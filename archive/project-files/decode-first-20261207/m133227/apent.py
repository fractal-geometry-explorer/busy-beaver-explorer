from dm import fast
from collections import Counter
import sys
s=('D0',0,0,4); N=int(float(sys.argv[1])); C=Counter(); small=[]
for i in range(N):
    p=s; s=fast(s)
    if s is None: print("HALT",p); break
    if p[0]=='B' and s[0]=='A_pos':
        a,k=s[1],s[2]
        t=0; kk=k
        while kk%3==1: t+=1; kk//=3
        nd=kk%3
        if a<=12: small.append((i,a,k%3**8,t,nd))
        C[(min(a,13), min(t,13))]+=1
print(len(small)); print(small[:80])
print(sorted(C.items())[:80])
