import pickle,sys
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
seen={}
out=open(sys.argv[2],'w')
for k in range(1,int(sys.argv[1])+1):
    EVT.clear(); wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    prevn=None
    runs=[]
    for (vb,nb,Z,va,na,nov) in EVT:
        if nov==1 and na==nb:
            if prevn!=nb: runs.append([nb,[]])
            inc=Z//2 if Z%2==0 else (Z-1)//2
            runs[-1][1].append((M(nb)-vb, 2*4**nb-Z, inc-(M(nb)-vb)))
            prevn=nb
        else: prevn=None
    for n,r in runs:
        y0,x1,I1=r[0]
        key=(n,len(r),y0,x1)
        if key not in seen:
            seen[key]=k
            print(k,'n',n,'runlen',len(r),'y0',y0,'x1',x1,'I1',I1,'lo',I1-2*n-5,'hi',4**n-I1,file=out,flush=True)
