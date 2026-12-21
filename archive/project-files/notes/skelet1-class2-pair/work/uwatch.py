import sys,time; sys.path.insert(0,'py')
from counter import *
M=sys.argv[1]; secs=float(sys.argv[2])
st,s0,k0=first_K(M); cnt=[0]; prev=[None]; t0=time.time(); nch=[0]
def sh(J): return ' '.join(w if n==1 else '%s^%s'%(w,n) for w,n in J)
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    J,ds,a,b=state
    if len(J)>40:
        key=sh(J[9:40])
        if key!=prev[0]:
            nch[0]+=1
            if nch[0]%int(sys.argv[3])==0: print(cnt[0],round(time.time()-t0),'nd',len(ds),key[:250]); sys.stdout.flush()
            prev[0]=key
    return time.time()-t0<secs
r=drive(st,s0,k0,log); print('end',cnt[0],r[0],'changes',nch[0])
