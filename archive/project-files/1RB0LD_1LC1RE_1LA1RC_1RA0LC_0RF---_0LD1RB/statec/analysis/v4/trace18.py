import pickle,sys,time,os
ARG=sys.argv[1:]
sys.path.insert(0,'/tmp/w/statec/eng'); sys.argv=['x']
os.environ.setdefault('BFSN','120'); os.environ.setdefault('FARK','6')
from driver2 import *
from fractions import Fraction
W=(1,0,1,1,1,1,1,1,1);W2=(1,1,1,1,0,1,1,1,1);KR=40;MARGIN=6
def blocks(c): return [j for j,(w,n) in enumerate(c[1]) if (w==W or w==W2) and n>=50]
def bigs(c): return [c[1][j][1] for j in blocks(c)]
st=pickle.load(open('/tmp/w/statec/analysis/v3/pre18.pkl','rb')); c=st['c']; wts=st['w']; per=st['per']
A=bigs(c)[-KR:]
T=sorted((Fraction(A[i],wts[i]),KR-i) for i in range(KR)); tmin,kmin=T[0]
D=int(ARG[0])
idx=blocks(c)[-KR:]; r=list(c[1])
for i,j in enumerate(idx):
    w,n=r[j]; r[j]=(w,n-D*wts[i]); assert r[j][1]>0
c=(c[0],r,c[2],c[3]); n=0
def s(w): return ''.join(map(str,w))
NF=int(ARG[1])
t0=time.time(); atL=False; atR=False; vis=0
snaps=[]
while n<int(ARG[2]):
    res,cmds,c=drive2(c,1); n+=len(cmds)
    if res!='MAXCMDS': print('RES',res,n); break
    L=len(c[0])<=3; R=len(c[1])<=3
    if L and not atL:
        tl=[(s(w),nn) for w,nn in c[1][-NF:]]
        print('Ledge n=%d'%n, c[2],c[3], tl, flush=True); snaps.append(('L',n,c))
    if R and not atR:
        vis+=1
        tl=[(s(w),nn) for w,nn in c[0][:NF]]   # left list reversed near head = far end
        print('Redge n=%d vis=%d'%(n,vis), c[2],c[3], 'Rlist',[(s(w),nn) for w,nn in c[1]], 'L', tl, flush=True)
    atL=L; atR=R
pickle.dump(snaps,open('/tmp/w/snaps18_%d.pkl'%D,'wb'))
print('time',time.time()-t0)
