import numpy as np
a={}
for s in (0,5,3):
    x=np.fromfile('h%d.bin'%s,dtype=np.uint64).reshape(-1,2)
    a[s]=x
    print(s,len(x),'last step',x[-1,1],'unique hashes',len(np.unique(x[:,0])))
for p,q in ((0,5),(0,3),(5,3)):
    c=np.intersect1d(a[p][:,0],a[q][:,0])
    print(p,q,'common',len(c))
