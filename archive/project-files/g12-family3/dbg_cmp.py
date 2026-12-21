import json, numpy as np, sys
from jump import *
import jumper
from jumper import *
from costfit import tones
E=[json.loads(l) for l in open('epochstarts.jsonl')]
nn=int(sys.argv[1])
e=[x for x in E if x['n']==nn][0]; n=e['n']; s=e['s']
B=n+5
o=seg(s,0,0,'F',B,4001,quiet=0)
Ds=[(int(o[a+1]),Cfg(o[a+5],int(o[a+4]))) for a in range(0,len(o),6) if o[a]=='EV' and o[a+2]=='D']
m=detect_m([d[1] for d in Ds[:9]])
digits,why=probe(Ds[0][1],B,1+3*m); z0=readz(Ds[0][1],digits)
print('m',m,'digits',''.join(d[0] for d in digits),[d[1] for d in digits][:8],why)
Xb=Ds[-1][1]; iL=readL(Xb,m); zz=z0+len(Ds)-1
cap=1<<sum(map(dbits,digits)); N=min(cap-1-zz,(1<<m)-1-iL)-8
# measured table
def cost(Lv,zv):
    Y=writeL(Xb,m,Lv); Y,ov=writez(Y,digits,zv)
    r=count(Y,B); return r[1]
T00=cost(0,0)
print('Tl',[cost((1<<k)-1,0)-T00 for k in range(0,12)])
sh=0; rows=[]
for i,d in enumerate(digits):
    nb=dbits(d)
    rows.append((i,d,[cost(0,(v<<sh)|((1<<sh)-1))-T00 for v in range((1<<nb)-1)]))
    sh+=nb
for r in rows: print(r)
tot,why=measured_jump(Xb,B,m,digits,iL,zz,N)
KEYS=keyset(digits)
rows=[];y=[]
for j in range(len(Ds)-1):
    f=zfeat(digits,z0+j,z0+j+1)
    rows.append([1,tones(readL(Ds[j][1],m))]+[f.get(k,0) for k in KEYS]); y.append(Ds[j+1][0]-Ds[j][0])
A=np.array(rows,float); c=np.linalg.lstsq(A,np.array(y,float),rcond=None)[0]
tf=c[0]*N+c[1]*sum_tones(iL,N); zt=ztrans_counts(digits,zz,N)
for ki,k in enumerate(KEYS): tf+=c[2+ki]*zt[k]
print('N',N,'meas',tot,'fit',tf, int(round(tf))-tot, np.round(c,4), KEYS)
# exact integer recomputation of the fit model with rounded coefficients
