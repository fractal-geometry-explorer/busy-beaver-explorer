import sys,pickle,time,os
sys.path.insert(0,'/tmp/w/eng')
os.environ.setdefault('BFSN','120')
from driver2 import *
from engine import *
S=pickle.load(open('snaps.pkl','rb'))
L=[(i,c) for i,k,c in S if len(c[0])<=2]
i0,c=L[-1]
D=int(sys.argv[1]); KMAX=158
W=(1,0,1,1,1,1,1,1,1)
idx=[j for j,(w,n) in enumerate(c[1]) if n>=50 and w==W]
r=list(c[1])
for k in range(1,KMAX+1):
    j=idx[-k]; w,n=r[j]; r[j]=(w,n-D*4**(k-1)); assert r[j][1]>0,(k,n)
c=(c[0],r,c[2],c[3])
print('R1..R3',[r[idx[-k]][1] for k in (1,2,3)])
t0=time.time(); n=0
while n<int(sys.argv[2]):
    res,cmds,c=drive2(c,200); n+=len(cmds)
    big=[x for w,x in c[1] if x>=50 and w==W]
    print(n,res,'R1..3',big[-3:] if len(big)>=3 else big,'lens',len(c[0]),len(c[1]),c[2],c[3],'%.0fs'%(time.time()-t0),flush=True)
    if res!='MAXCMDS': break
pickle.dump(c,open('synth_end_%d.pkl'%D,'wb'))
