import sys
from jump import *
from lib import epochs
def feats(digits,z0,z1):
    # digits passed by the carry from z0 to z1=z0+1: count words/bits that went max->0
    w=b=0; sh=0
    for d in digits:
        nb=dbits(d); v0=(z0>>sh)&((1<<nb)-1); v1=(z1>>sh)&((1<<nb)-1)
        if v0==(1<<nb)-1 and v1==0:
            if d[0]=='w': w+=1
            else: b+=1
        else: break
        sh+=nb
    return w,b
def tones(i):
    c=0
    while i&1: c+=1; i>>=1
    return c
def fit(path,which,narr=6001):
    E=epochs(path); t,n,R=E[which]; B=n+5; m=(n-1)//3-2
    o=seg('0'+'1'*n+R,0,0,'F',B,narr,quiet=0)
    evs=[(int(o[i+1]),o[i+2],Cfg(o[i+5],int(o[i+4]))) for i in range(0,len(o),6) if o[i]=='EV']
    D=[e for e in evs if e[1]=='D']
    digits,why=probe(D[0][2],B,B+8)
    z0=readz(D[0][2],digits)
    rows=[]
    for j in range(len(D)-1):
        dt=D[j+1][0]-D[j][0]
        w,b=feats(digits,z0+j,z0+j+1)
        rows.append((tones(j),w,b,dt))
    return rows,digits,z0,m
if __name__=="__main__":
    rows,digits,z0,m=fit(sys.argv[1],int(sys.argv[2]))
    from collections import defaultdict
    g=defaultdict(set)
    for a,w,b,dt in rows: g[(a,w,b)].add(dt)
    for k in sorted(g): print(k,sorted(g[k]))
