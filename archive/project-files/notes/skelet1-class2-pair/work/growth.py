import sys,pickle,time; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
worst=10**9; t0=time.time()
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b)
    c=cut(it); m=10**9; arg=None
    for d,x in enumerate(it[c:]):
        if isinstance(x,tuple) and len(x)==3:
            g=min(x[1],x[2]).bit_length()-d
            if g<m: m,arg=g,(d,x[0],x[1].bit_length(),x[2].bit_length())
    if m<worst: worst=m; print(n,r,'cut',c,'len',len(it),'min log2(min(u,v))-depth =',m,'at',arg,flush=True)
    if n%3000==0: print(n,'%.0fs'%(time.time()-t0),'current',m,arg,flush=True)
print('worst',worst)
