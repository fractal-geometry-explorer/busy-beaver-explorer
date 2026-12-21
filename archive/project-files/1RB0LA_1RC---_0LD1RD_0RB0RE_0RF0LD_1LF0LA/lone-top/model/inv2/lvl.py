import pickle,sys
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
R=set(int(a) for a in sys.argv[2:])
for k in range(1,int(sys.argv[1])+1):
    EVT.clear()
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    if k in R:
        print('round',k+1)
        for (vb,nb,Z,va,na,nov) in EVT:
            if nov>=1 and nb<=int(__import__("os").environ.get("NMAX","40")) and nb>=int(__import__("os").environ.get("NMIN","0")):
                print('  n',nb,'nov',nov,'y_b',M(nb)-vb,'x',2*4**nb-Z,'Zpar',Z%2,'y_a',M(na)-va if na==nb else ('n->%d'%na))
