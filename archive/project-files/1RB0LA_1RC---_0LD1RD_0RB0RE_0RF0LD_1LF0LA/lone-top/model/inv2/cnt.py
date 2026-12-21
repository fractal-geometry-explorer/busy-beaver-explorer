import pickle,sys,collections
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
exec(open('wstruct.py').read().split("def fmt")[0].split("def geo")[1].join(["def geo",""])) if False else None
def geo(g):
    k=(g+2)//2; 
    import math
    b=k.bit_length()-1
    return b//2 if b%2==0 and 2*4**(b//2)-2==g else None
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
A,B=int(sys.argv[1]),int(sys.argv[2])
def packs(W):
    P=[];cur=[];i=0
    while i<len(W):
        if W[i:i+4]==TAIL: P.append(cur); cur=[]; i+=4; continue
        cur.append(W[i][1]); i+=2
    return P
for k in range(1,B+1):
    EVT.clear(); Win=W
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    if k>=A:
        ov=collections.Counter(nb for (vb,nb,Z,va,na,nov) in EVT if nov==1 and na==nb)
        P=packs(Win)
        print(k,'packets (nonq leads):',[len([g for g in p if geo(g) is None]) for p in P],'overflows by n:',sorted(ov.items()))
