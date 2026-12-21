import pickle,sys
sys.path.insert(0,'/tmp')
from lm4 import M4 as M3
exec(open('/tmp/initmodel4.py').read().split('for A in As:')[0])
A=int(sys.argv[1]); ev=pickle.load(open(sys.argv[2],'rb'))
c1=chain(byA[A]); m=M3()
for l,(f,o) in enumerate(c1): m.pend[l+1]=topend(f,o)
print('pend',m.pend)
m.fill(2*A+2,1)
real=[(e[2],e[3],e[4]) for e in ev if e[5]>=0 and e[0]=='gap']
mod=[x for x in m.log if x[1]!="E"]
bad=0
for i in range(max(len(real),len(mod))):
    r=real[i] if i<len(real) else ''; q=mod[i] if i<len(mod) else ''
    if not q or r!=q[2:]: bad+=1
    if bad==1: print('DIFF',i,r,q)
print('events',len(real),len(mod),'first diff', bad)
for i in []:
    r=real[i] if i<len(real) else ''; q=mod[i] if i<len(mod) else ''
    print(i,r,q)
