import pickle,sys,collections
exec(open('rsim2.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim2.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
C=collections.Counter(); minrem=None; minn={}
for k in range(1,int(sys.argv[1])+1):
    STAT.clear()
    wall,Wp,fl=predict(W); assert not fl, (k,fl)
    W=[[0,wall+19],[1,6]]+Wp
    if k<=8: assert W==WS[k+1][6:]
    for s in STAT:
        if s[0]=='exh-rem': minrem=s[1] if minrem is None else min(minrem,s[1])
        else:
            C[(s[0],s[2])]+=1; key=(s[0],s[2]); minn[key]=min(minn.get(key,999),s[1])
print('rounds',k,'marker kinds (parity, value mod 4 before last inc/borrow):',dict(C))
print('min counter length n at marker per kind:',minn)
print('min remaining zeros at a mid-gap exhaust:',minrem)
