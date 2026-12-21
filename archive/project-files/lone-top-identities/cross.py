import sys; sys.path.insert(0,'.')
from absim import make
from abextra import go
from fractions import Fraction as F
def v4(x):
    x=abs(x); k=0
    while x and x%4==0: x//=4; k+=1
    return k
def crossings(n, m0=3):
    S=make(n); X=S['X']; U=S['U']; Np=S['Np']; Xl=4**n; N=2*n
    ylead=lambda m: int(N + F(240*Xl-12,19)*U[m-1] + F(Xl*(1747-384*n),76) - F(144*n+967,152))
    kind='A'; m=m0; land=ylead(m); P=[0]; out=[]
    for p in range(10*n):
        es,why=S['step'](kind,land,P)
        ws=list(P)+([-2,-(X//4)-2] if kind=='A' else [])
        if es and len(es)<len(ws):
            u=4*es[-1]-3*ws[len(es)]; out.append((p,kind,len(es),why,u-X))
        if not es: break
        land=-3*land+S['D'](kind,m); kind='B' if kind=='A' else 'A'; m+=1; P=es
    return X,out
X,out=crossings(int(sys.argv[1]))
for p,kind,l,why,d in out:
    if why=='u>X': print(p,kind,l,'u-X = %.4gX'%(d/X), [d%(3**k) for k in range(1,7)])
