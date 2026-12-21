import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b)
    if n%1500==0:
        c=cut(it); print(n,'cut',c,[(x[0],x[1],x[2]) for x in it[c-1:c+3]],flush=True)
