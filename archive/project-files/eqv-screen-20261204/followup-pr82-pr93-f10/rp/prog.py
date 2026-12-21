import sys,time
sys.path.insert(0,'.')
from rp import *
M=sys.argv[1]; k=int(sys.argv[2]); N=int(float(sys.argv[3])); T=float(sys.argv[4]) if len(sys.argv)>4 else 60
s=Sim(M,k); t=time.time(); r='max'
while time.time()-t<T:
    r=s.run(s.nmacro+20000)
    if r!='max': break
mx=max([c for _,c in s.L+s.R if isinstance(c,int)]+[0])
print(M,'k',k,r if r=='max' else r[:3],'macro',s.nmacro,'rules',s.nrules,'applied',s.napply,'maxcount ~10^%d'%(len(str(mx))-1),'stack',len(s.L),len(s.R),'%.0fs'%(time.time()-t))
