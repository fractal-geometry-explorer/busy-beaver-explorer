import pickle
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
ok=bad=0; badl=[]
for k in range(1,120):
    EVT.clear()
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    for (vb,nb,Z,va,na,nov) in EVT:
        if nov==1 and na==nb:   # one overflow, n restored
            pred=4*vb+2*Z-12*4**nb if Z%2==0 else 4*vb+2*(Z-1)-12*4**nb-8
            if pred==va: ok+=1
            else: bad+=1; badl.append((k,nb,Z%2,va-pred))
print(ok,bad,badl[:10])
