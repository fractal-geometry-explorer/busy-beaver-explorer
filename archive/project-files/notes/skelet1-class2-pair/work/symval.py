import sys,pickle; sys.path.insert(0,'py')
from fastabs import fstep
from absrle import fmtI
it0,a0,b0=pickle.load(open(sys.argv[1],'rb')); N=int(sys.argv[2]); TB=int(sys.argv[3])
H=2**400; TH=2**TB
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
def trim(it):
    i=cut(it); return it[:i]+[(1,H,H)]
def head(it): return fmtI(it[:int(sys.argv[4])],0,0)[:-10]
R=[]; it,a,b=it0,a0,b0
for n in range(N):
    h=head(it)
    if not R or R[-1]!=h: R.append(h)
    it,a,b,r,k=fstep(it,a,b)
T=[]; it,a,b=trim(it0),a0,b0
for n in range(N):
    h=head(it)
    if not T or T[-1]!=h: T.append(h)
    if len(T)>len(R)+3: break
    it,a,b,r,k=fstep(it,a,b); it=trim(it)
    if a<H: a=H+(a%2)
    if b<H: b=H+(b%2)
m=0
while m<min(len(R),len(T)) and R[m]==T[m]: m+=1
print('R',len(R),'T',len(T),'agree',m)
if m<min(len(R),len(T)): print(' R',R[m][:300]); print(' T',T[m][:300])
