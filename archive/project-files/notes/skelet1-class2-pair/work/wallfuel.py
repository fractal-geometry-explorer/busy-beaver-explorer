import sys,time,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from inv10 import Rof
def walls(it):
    out=[]
    for i,x in enumerate(it):
        if isinstance(x,tuple) and len(x)==3 and ((x[0]==1 and x[1]==1) or (x[0]==0 and x[1]==0)) and i>0:
            j=i-1; above=[]
            while j>=0 and isinstance(it[j],tuple) and len(it[j])==3 and not ((it[j][0]==1 and it[j][1]==1) or (it[j][0]==0 and it[j][1]==0)):
                above.insert(0,it[j]); j-=1
            # increments left before 'above' overflows: TM10 value count = Rof over above digits (d0 counts)
            R=Rof(above[::-1]) if above else 0
            out.append((i,x,len(above),R, it[j] if j>=0 else 'TOP'))
    return out
M=sys.argv[1]; secs=float(sys.argv[2])
st,s0,k0=first_K(M); cnt=[0]; worst={}; t0=time.time()
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    p=parse_tokens(build(*state))
    if p is None: return True
    for i,x,n,R,lim in walls(p[0]):
        V=x[2]; slack=V-2*R
        key=(n,str(lim)[:12])
        if key not in worst or slack<worst[key][0]: worst[key]=(slack,cnt[0],x,R)
    return time.time()-t0<secs
drive(st,s0,k0,log); print(cnt[0])
for k,v in sorted(worst.items(),key=lambda kv:kv[1][0])[:25]: print(k,v)
neg=[(k,v) for k,v in worst.items() if v[0]<1]
print('walls with slack<1:',len(neg)); [print(x) for x in neg[:10]]
