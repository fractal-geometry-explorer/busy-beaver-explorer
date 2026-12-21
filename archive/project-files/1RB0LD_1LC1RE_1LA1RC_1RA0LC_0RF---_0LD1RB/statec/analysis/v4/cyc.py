import pickle,sys,os,math
ARG=sys.argv[1:]; sys.argv=['x']
os.environ.setdefault('BFSN','120'); os.environ.setdefault('FARK','6')
sys.path.insert(0,'/tmp/w/statec/eng'); sys.path.insert(0,'/tmp/w')
from driver2 import *
from digits import *
W2=(1,1,1,1,0,1,1,1,1);KR=40
def blocks(c): return [j for j,(w,n) in enumerate(c[1]) if (w==W or w==W2) and n>=50]
st=pickle.load(open('/tmp/w/statec/analysis/v3/pre18.pkl','rb')); c=st['c']; wts=st['w']
D=int(ARG[0]); idx=blocks(c)[-KR:]; r=list(c[1])
for i,j in enumerate(idx):
    w,n=r[j]; r[j]=(w,n-D*wts[i])
c=(c[0],r,c[2],c[3]); n=0; snaps=[]
while len(snaps)<int(ARG[1]):
    res,cmds,c=drive2(c,1); n+=len(cmds)
    if res!='MAXCMDS': print('RES',res,n); break
    for cm in cmds:
        ts=[t for segs in cm[2] for (tl,xs) in segs for t in tl] if cm[0]=='b' else []
        if cm[0]=='b' and cm[1]>0 and len(ts)==400 and ts[0]>10**240:
            snaps.append((n,c)); print('snap',n,flush=True)
pickle.dump(snaps,open('/tmp/w/cyc_%s.pkl'%ARG[0],'wb'))
for (n1,a),(n2,b) in zip(snaps,snaps[1:]):
    ka,da,_=bcfg(a); kb,db,_=bcfg(b)
    print('cycle',n1,'->',n2,'left equal',a[0]==b[0],'k equal',ka==kb,'ndig',len(da),len(db))
    N=len(da); diffs=[]
    for i,((p,x),(q,y)) in enumerate(zip(da,db)):
        if p!=q or x!=y: diffs.append((N-i,p,q,x-y))
    print(' ndiffs',len(diffs))
    for kk,p,q,dd in diffs[:8]+diffs[-6:]: print('  k=%d %s->%s loss=%s ratio_to_4^(k-1)=%s'%(kk,p,q,dd, dd/4**(kk-1)))
