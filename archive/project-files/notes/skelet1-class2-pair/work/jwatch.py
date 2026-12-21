import sys,time; sys.path.insert(0,'py')
from counter import *
M=sys.argv[1]; secs=float(sys.argv[2])
st,s0,k0=first_K(M); cnt=[0]; prev=[None]; t0=time.time()
def sh(J): return ' '.join(w if n==1 else '%s^%s'%(w,n) for w,n in J[:40])
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    J,ds,a,b=state
    key=(sh(J),len(ds))
    if key!=prev[0]:
        print(cnt[0],'sw 2^%d'%sweeps.bit_length(),'len(J)',len(J),'nd',len(ds),'J:',key[0][:300]); prev[0]=key; sys.stdout.flush()
    return time.time()-t0<secs
r=drive(st,s0,k0,log); print('end',cnt[0],r[0])
