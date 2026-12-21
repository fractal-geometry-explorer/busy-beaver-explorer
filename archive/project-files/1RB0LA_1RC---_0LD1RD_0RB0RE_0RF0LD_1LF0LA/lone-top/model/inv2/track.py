import pickle
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
T=436572943989417426036
for k in range(1,125):
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    if k>=107:
        g=[x[1] for x in W if x[0]==0]
        hits=[(i,v-T) for i,v in enumerate(g) if abs(v-T)<10**12]
        print('W_%d'%(k+1),'len',len(g),'hits (index, value - block):',hits)
