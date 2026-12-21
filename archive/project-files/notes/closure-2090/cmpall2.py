import pickle,sys
sys.path.insert(0,'/tmp')
from lm4 import M4, epoch
exec(open('/tmp/initmodel4.py').read().split('for A in As:')[0])
ev=pickle.load(open('/tmp/trall.pkl','rb'))
starts=dict((A,st) for st,A in pickle.load(open('/tmp/far.pkl','rb'))[0])
def realev(A):
    i=As.index(A); s0=starts[A]; s1=starts[As[i+1]]
    return [(e[2],e[3],e[4]) for e in ev if s0<=e[1]<s1 and e[5]>=0 and e[0]=='gap']
A0=int(sys.argv[1]); shift=sys.argv[2]=='1'
m=M4()
for l,(f,o) in enumerate(chain(byA[A0])): m.pend[l+1]=topend(f,o)
A=A0
while A in As and As.index(A)+1<len(As) and As[As.index(A)+1] in starts and A<1e8:
    m.log=[]; A2=epoch(m,A,shift)
    q=[x[2:] for x in m.log if x[1]!='E']; r=realev(A)
    i=next((i for i in range(max(len(r),len(q))) if i>=len(r) or i>=len(q) or r[i]!=q[i]),None)
    print('A=%d -> model %d run %d; events %d/%d %s'%(A,A2,As[As.index(A)+1],len(r),len(q),'ALL MATCH' if i is None else 'diff at %d: %s | %s'%(i,r[i:i+2],q[i:i+2])))
    if A2!=As[As.index(A)+1]: break
    A=A2
