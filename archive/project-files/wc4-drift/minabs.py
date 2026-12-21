import sys,time
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py')
sys.setrecursionlimit(10000)
import macro4 as M; M.use('twin')
sys.path.insert(0,'/tmp/wc4'); from events_lib import *
st,T=M.start_state(int(3e7)); cyc=M.Cycles(); t0=time.time(); best={}
while time.time()-t0<float(sys.argv[1]):
    st2,s2,k=M.advance(st)
    if s2 is None: break
    cyc.add(M.LASTKEY[0],st,s2,k); st,T=st2,T+s2
    r=cyc.try_skip(st)
    if r: st,T=r[0],T+r[1]
    d=st[1]
    for i in range(len(d)-1):
        a,b=d[i],d[i+1]
        if a[0] in PH and b[0] in PH:
            kk=K(a,b); v=Dl(a,b)
            if kk not in best or abs(v)<abs(best[kk][0]): best[kk]=(v,T,i)
for k in sorted(best): print('K',k,'min|D|',best[k][0],'at step %.3e'%float(best[k][1]),'index',best[k][2])
