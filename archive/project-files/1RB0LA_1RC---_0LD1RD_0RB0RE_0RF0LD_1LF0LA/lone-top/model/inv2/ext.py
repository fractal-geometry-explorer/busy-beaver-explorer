import pickle
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
seen=set()
for k in range(1,130):
    EVT.clear(); wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    prevn=None; idx=0
    for j,(vb,nb,Z,va,na,nov) in enumerate(EVT):
        if nov==1 and na==nb:
            idx = idx+1 if prevn==nb else 1; prevn=nb
            inc=Z//2 if Z%2==0 else (Z-1)//2
            Ip=inc-(M(nb)-vb)
            lo=Ip-2*nb-5; hi=4**nb-Ip
            for tag,val in (('lo',lo),('hi',hi)):
                if val<5000 and (tag,nb,val) not in seen:
                    seen.add((tag,nb,val)); print('round',k,tag,val,'n',nb,'index in run',idx,'Zpar',Z%2,'y_prev',M(nb)-vb)
        else: prevn=None
