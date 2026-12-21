import sys, pickle
from fix import Lang, run
import vxrec as vx
K,grams=pickle.load(open(sys.argv[1],'rb'))
L=Lang(K,grams); res=run(L,'0011100'); print(res)
x=vx.VX(vx.M1); x.start()
bad=[0]; tot=[0]
def rec(self,i,kind):
    if kind: return
    w=''.join(map(str,self.t[i:]))
    q=L.pre(L.start,w); tot[0]+=1
    if q not in L.A:
        if bad[0]<5: print('NOT IN A: round',self.round_no,'pos',i,w[:60])
        bad[0]+=1
vx.REC=rec
while x.round_no<int(sys.argv[2]): x.round()
print('checked',tot[0],'outside A',bad[0])
