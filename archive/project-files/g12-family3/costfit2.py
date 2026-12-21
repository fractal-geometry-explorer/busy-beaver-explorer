import sys, numpy as np
from costfit import *
def zfeat(digits,z0,z1):
    f={}
    sh=0
    for d in digits:
        nb=dbits(d); v0=(z0>>sh)&((1<<nb)-1); v1=(z1>>sh)&((1<<nb)-1)
        if v0!=v1: f[(d[0],v0)]=f.get((d[0],v0),0)+1
        sh+=nb
    return f
KEYS=[('w',0),('w',1),('w',2),('w',3),('b',0),('b',1)]
def build(path,which,narr):
    E=epochs(path); t,n,R=E[which]; B=n+5; m=(n-1)//3-2
    o=seg('0'+'1'*n+R,0,0,'F',B,narr,quiet=0)
    evs=[(int(o[i+1]),o[i+2],Cfg(o[i+5],int(o[i+4]))) for i in range(0,len(o),6) if o[i]=='EV']
    D=[e for e in evs if e[1]=='D']
    digits,why=probe(D[0][2],B,B+8); z0=readz(D[0][2],digits)
    X=[];y=[]
    for j in range(len(D)-1):
        f=zfeat(digits,z0+j,z0+j+1)
        X.append([1,tones(j)]+[f.get(k,0) for k in KEYS]); y.append(D[j+1][0]-D[j][0])
    return np.array(X,float),np.array(y,float),digits,z0
if __name__=="__main__":
    X,y,digits,z0=build(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
    c,res,rk,sv=np.linalg.lstsq(X,y,rcond=None)
    print(''.join(d[0] for d in digits), np.round(c,3), 'maxerr',np.abs(X@c-y).max(), 'rank',rk)
