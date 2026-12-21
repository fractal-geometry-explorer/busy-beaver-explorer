import pickle,collections
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
# per overflow: n, x = 2*4^n - Z, y_prev ; ratios r1 = (x/2+y)/4^n (need >= ~0), r2 = I'/4^n (need <=1)
mn=collections.defaultdict(lambda:[9,-9,9,-9]); gap=collections.defaultdict(lambda:None); lo=collections.defaultdict(lambda:None)
for k in range(1,160):
    EVT.clear(); wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    for (vb,nb,Z,va,na,nov) in EVT:
        if nov==1 and na==nb:
            inc=Z//2 if Z%2==0 else (Z-1)//2
            Ip=inc-(M(nb)-vb)
            r=Ip/4**nb; m=mn[nb]
            m[0]=min(m[0],r); m[1]=max(m[1],r)
            s=(Ip-(2*nb+5)); m[2]=min(m[2],s/4**nb)
            d=4**nb-Ip; gap[nb]=d if gap[nb] is None else min(gap[nb],d); lo[nb]=s if lo[nb] is None else min(lo[nb],s)
for n in sorted(mn): print('n',n,'min 4^n-I\'',gap[n],'min I\'-2n-5',lo[n]); print(n, 'I\'/4^n in [%.6f, %.6f]'%(mn[n][0],mn[n][1]), ' min (I\'-2n-5)/4^n %.3g'%mn[n][2])
