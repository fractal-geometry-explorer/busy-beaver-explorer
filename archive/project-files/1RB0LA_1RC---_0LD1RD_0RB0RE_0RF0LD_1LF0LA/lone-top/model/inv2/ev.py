import pickle,sys
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
K=int(sys.argv[1]); N=int(sys.argv[2])
for k in range(1,K+1):
    EVT.clear(); wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
for j,(vb,nb,Z,va,na,nov) in enumerate(EVT):
    if abs(nb-N)<=4 or abs(na-N)<=4:
        f=lambda v,n: ('M-%d'%(M(n)-v)) if 0<=M(n)-v<10**6 else ('%.4g'%v)
        print(j,'nb',nb,'vb',f(vb,nb),'Z-2X',Z-2*4**nb,'na',na,'va',f(va,na),'nov',nov)
