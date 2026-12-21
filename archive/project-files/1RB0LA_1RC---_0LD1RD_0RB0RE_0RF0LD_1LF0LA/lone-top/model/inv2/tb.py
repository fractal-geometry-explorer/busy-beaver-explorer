import pickle
exec(open('rsim3.py').read().split("WS=pickle")[0])
exec("def predict"+open('rsim3.py').read().split("def predict")[1].split("print('===")[0])
WS=pickle.load(open('W9.pkl','rb')); W=WS[1][6:]
for k in range(1,108):
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    if k==107:
        for j in range(len(MM)-1):
            if MM[j][1]==16 and MM[j+1][1]==34:
                print('block', (MM[j+1][0]-MM[j][0])-4*18-6)
exec(open('sym.py').read().split("print(")[0])
from fractions import Fraction as Fr
n=16; Xn=4**n; Yn=13851269553
Mn_=lambda m:(2*4**(m+1)-5)//3
Ip=(Mn_(n)-Yn)//4-Mn_(n)+3*Xn
R=436572943984889814385
dc=2*Ip+6+(2*Xn-32)//3+4*(n-2)+6*0+23+R+6+4+2*145
print('formula', dc-4*(n+2)-6)
