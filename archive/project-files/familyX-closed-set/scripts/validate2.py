import sys, pickle
from fix import Lang, run
import vxrec as vx
K,grams=pickle.load(open(sys.argv[1],'rb'))
L=Lang(K,grams); res=run(L,'0011100'); print(res)
x=vx.VX(vx.M1); x.start()
orig=vx.VX.V
cnt=[0]
def V(self,i,n):
    w0=''.join(map(str,self.t[i:]))
    if n!=1: return orig(self,i,n)
    r=orig(self,i,1)
    w1=''.join(map(str,self.t[i:]))
    q0=L.pre(L.start,w0); q1=L.pre(L.start,w1)
    if q0 in L.A and q1 not in L.rho[q0] and cnt[0]<3:
        cnt[0]+=1; print('VIOLATION arg',w0[:40],'res',w1[:40], 'q0 in A', q0 in L.A, 'rho size', len(L.rho[q0]))
    return r
vx.VX.V=V
while x.round_no<int(sys.argv[2]) and cnt[0]<3: x.round()
