from bstep1re import *
c=([1,2],1,[])
Bs=[]
for i in range(3_000_000):
    W,a,G=c
    if len(W)==1 or (len(W)==2 and W[0]==1):
        w=sum(W)+len(W)-1; B=(w-2)//2
        if not Bs or Bs[-1]!=B: Bs.append(B)
    c2=bstep(c)
    if c2 is None: print("FAIL",i,c); break
    c=c2
print(Bs)
