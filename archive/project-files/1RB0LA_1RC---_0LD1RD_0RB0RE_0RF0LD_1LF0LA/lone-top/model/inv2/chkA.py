import pickle,sys
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
from collections import Counter
C=Counter()
for k in range(1,int(sys.argv[1])+1):
    EVT.clear(); wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    for j in range(1,len(EVT)):
        vb,nb,Z,va,na,nov=EVT[j]
        if nov==1 and na==nb and 0<M(nb)-vb<10**4:   # A-type first (small y0)
            pb=EVT[j-1]
            if not(pb[5]==0 and pb[4]==nb): continue
            if EVT[j-2][4]==nb and EVT[j-2][5]==1: continue  # not first of run
            y0B=M(pb[1])-pb[0]; Zb=pb[2]
            C[('A',nb,M(nb)-vb-4*nb,'prev n',pb[1],'Zodd',Zb%2,'incs-y0B+n',(Zb-1)//2-y0B+pb[1])]+=1
for c in sorted(C.items()): print(c)
