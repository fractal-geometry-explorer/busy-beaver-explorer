import pickle,sys
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
K=int(sys.argv[1])
for k in range(1,K+1):
    EVT.clear(); Win=W
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
print('W in:',[g if g<10**6 else 'L%d'%len(str(g)) for s,g in Win if s==0][:60])
for e in EVT:
    vb,nb,Z,va,na,nov=e
    print(nb,'->',na,'nov',nov,'Z',Z,'y_b',M(nb)-vb, 'y_a', M(na)-va)
