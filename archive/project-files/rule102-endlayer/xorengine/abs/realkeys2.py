import pickle,sys,collections,os
os.environ['KE']=sys.argv[3]
from absint import cls
import absgraph2 as A2
F,R=int(sys.argv[1]),int(sys.argv[2])
g=A2.Graph2(F,R)
seen=pickle.load(open(sys.argv[4],'rb'))
def ft(t):
    if t=='S': return 'S'
    sc,gp=t
    a=str(sc)
    return a+('$' if gp==-1 else '_%d'%gp)
def fk(k):
    if k[0]=='W': return '['+' '.join(ft(t) for t in k[1])+']'
    return '['+' '.join(ft(t) for t in k[1])+' .. '+' '.join(ft(t) for t in k[2])+']'
K=set()
for t in seen:
    k=None
    for a in reversed(t):
        k=g.cons(cls(a),k); K.add(fk(k))
open(sys.argv[5],'w').write('\n'.join(sorted(K))+'\n')
print(len(K))
