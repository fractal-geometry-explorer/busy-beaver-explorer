import sys
from trace import run
M='1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---'
def turns(n,nw,w,limit=4000):
    h,off=run(M,n,nw,w,limit=limit)
    out=[]; lastd=None
    for i in range(1,len(h)):
        d=h[i][2]-h[i-1][2]
        if d!=lastd:
            k,s,p,t=h[i-1]; out.append('%5d %s p=%3d '%(k,s,p)+t[:p+off]+'['+t[p+off]+']'+t[p+off+1:])
        lastd=d
    k,s,p,t=h[-1]; out.append('%5d %s p=%3d END '%(k,s,p)+t[:p+off]+'['+t[p+off]+']'+t[p+off+1:])
    return out
if __name__=='__main__':
    for l in turns(int(sys.argv[1]),int(sys.argv[2]),eval(sys.argv[3]),int(sys.argv[4])): print(l)
