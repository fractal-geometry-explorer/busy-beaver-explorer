import sys,time
from lazy6 import Batched6
import lazy5
sp=lambda x: None if x=='-' else (x.split(',')[0],x.split(',')[1],int(x.split(',')[2]))
tm,a,b,secs,maxN=sys.argv[1],sp(sys.argv[2]),sp(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5])
z=Batched6(tm,a,b); t=time.time()
# the clone in run_batched is turned into a plain Lazy3; keep its Side6 objects (class of sides is preserved by deepcopy)
while time.time()-t<secs: z.run_batched(500,maxN=maxN,verify=True)
print(tm,'verified',getattr(z,'verified',0),'bad',getattr(z,'bad',0),'log10raw',len(str(z.rawsteps()))-1)
