from inv import *
import collections
c=([1,2],1,[]); st=collections.Counter()
for i in range(3_000_000):
    j=J(c)
    if j is None: print("FAIL at",i,c); break
    st[j]+=1
    if bad(c): print("bad at",i); break
    c=bstep(c)
print(st)
