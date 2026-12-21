import sys, subprocess, threading
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py/bbtools')
sys.setrecursionlimit(1000000); threading.stack_size(512*1024*1024)
import regaccel as G
m,K,N,sec=sys.argv[1],int(sys.argv[2]),int(float(sys.argv[3])),float(sys.argv[4])
mm=G.mirror(m) if 'mir' in sys.argv[5:] else m
rec=[]
ob=G.Sim.basic
def basic(self,L,R,b,q,dd,ctx):
    if ctx is None and dd==1 and len(R)==1 and R is self.R and 0<self.steps<=N and len(rec)<3000:
        cells=''.join(format(s,'0%db'%K)*c for s,c in L[1:]).lstrip('0')
        rec.append((self.steps,'ABCDEFGH'[q],cells))
    return ob(self,L,R,b,q,dd,ctx)
G.Sim.basic=basic
out={}
def go():
    s=G.Sim(mm,K); s.run(sec); out['s']=s
th=threading.Thread(target=go); th.start(); th.join()
inp='\n'.join(str(r[0]) for r in rec)+'\n'
res=subprocess.run(['./snap',mm],input=inp,capture_output=True,text=True).stdout.split('\n')
bad=0
for r,l in zip(rec,res):
    p=l.split(' ')
    ok = len(p)==4 and int(p[0])==r[0] and p[1]==r[1] and p[2]==r[2] and p[3]=='1'
    if not ok:
        bad+=1
        if bad<3: print('DIFF at step',r[0],r[1],r[2][-60:],'| direct',l[:200])
print(m,'mir' if mm!=m else 'fwd',K,'snapshots',len(rec),'bad',bad,'reg reached ~1e%d'%(G.ndigits(out['s'].steps)-1),flush=True)
