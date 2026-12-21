import sys,pickle,time; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
t0=time.time(); n=0; sw=0
while time.time()-t0<float(sys.argv[1]):
    it,a,b,r,k=fstep(it,a,b); n+=1; sw+=k
    if n%20000==0: print(n,'%.0fs'%(time.time()-t0),'items',len(it),'sweeps~2^%d'%max(sw,1).bit_length(),flush=True)
print(n,len(it))
