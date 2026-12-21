import sys
sys.path.insert(0,'/tmp/inv/cl')
import ng2, full4, zrule
from full2 import run
v=sys.argv[1]; ml=int(sys.argv[2])
r2 = lambda e,b: (e%4!=3) or (b%4==2)
V={'base':(full4.base({2,3},2), full4.base({3,0},3)),'c2':(full4.base({2,3},2), full4.coupled({3,0},3,r2))}
a,b=V[v]; Z=zrule.zdfa()
J={1:ng2.minimize3(ng2.product3(full4.jdfa(a,2,ml),Z,lambda x,y:x and y)),
   2:ng2.minimize3(ng2.product3(full4.jdfa(b,3,ml),Z,lambda x,y:x and y))}
import pickle
G,words=pickle.load(open('/tmp/inv/cl/grams2_m14.pkl','rb'))
print(v,ml,"real accepted",{k:sum(J[k].acc(list(w)) for w in words[k]) for k in (1,2)},"of",{k:len(words[k]) for k in (1,2)},flush=True)
run(J,f"{v}+zrule minruns={ml}")
