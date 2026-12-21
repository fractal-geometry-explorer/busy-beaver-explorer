import pickle,sys,time
from fastabs import fstep_fb
from absrle import fmtI
it,a,b,n,hist=pickle.load(open(sys.argv[1],'rb'))
st=hist[-1]; t0=time.time()
for j in range(10**7):
    try: x,aa,bb,r,k=fstep_fb(*st)
    except RuntimeError as e: print('STEP',j,e,'state:',fmtI(st[0][:8],0,0)); break
    st=(x,aa,bb)
    if r.startswith('oracle') or j<3: print(j,r,fmtI(x[:8],0,0)[:200])
    if time.time()-t0>1000: print('timeout',j); break
