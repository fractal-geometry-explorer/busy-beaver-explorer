import pickle,sys,time
src=open('rsim2.py').read().split("WS=pickle")[0]
exec(src)
exec(open('rsim2.py').read().split("print('=== full W prediction')")[0].split("WS=pickle.load(open(sys.argv[1],'rb'))")[1].split("for k,R in")[0]) if False else None
exec("def predict"+open('rsim2.py').read().split("def predict")[1].split("print('===")[0])
ODD=[]
_run=run
WS=pickle.load(open('W9.pkl','rb'))
W=WS[1][6:]
NR=int(sys.argv[1]); t0=time.time()
for k in range(1,NR+1):
    wall,Wp,fl=predict(W)
    Wn=[[0,wall+19],[1,6]]+Wp
    gaps=[g for (s,g) in Wn if s==0]
    if k<=8: assert Wn==WS[k+1][6:], k
    mg=min(gaps)
    nodd=sum(1 for g in gaps if g%2==1)
    if fl or k%10==0 or mg<20:
        print('round',k,'len',len(Wn),'min gap',mg,'odd gaps',nodd,'max gap digits',len(str(max(gaps))),'flags',fl[:4],'t=%.0fs'%(time.time()-t0),flush=True)
    W=Wn
