import sys; sys.path.insert(0,'.')
from absim import make
from fractions import Fraction as F
from collections import Counter
def v3(x):
    if x==0: return 999
    k=0
    while x%3==0: x//=3; k+=1
    return k
def allsteps(n, m0=3):
    S=make(n); X=S['X']; U=S['U']; Np=S['Np']; Xl=4**n; N=2*n
    land=int(N + F(240*Xl-12,19)*U[m0-1] + F(Xl*(1747-384*n),76) - F(144*n+967,152))
    kind='A'; m=m0; P=[0]; out=[]
    for p in range(10*n):
        ws=list(P)+([-2,-(X//4)-2] if kind=='A' else [])
        e=4*land+(10 if kind=='A' else 0)-3*ws[0]
        if not (0<=e<=X-(2*Np+5)): break
        es=[e]; out.append((p,kind,0,X-e))
        for i,w in enumerate(ws[1:],1):
            u=4*e-3*w; out.append((p,kind,i,X-u))
            if u<0 or u>X-(2*Np+5): break
            es.append(u); e=u
        land=-3*land+S['D'](kind,m); kind='B' if kind=='A' else 'A'; m+=1; P=es
    return out
n=int(sys.argv[1])
out=allsteps(n)
for kind in 'AB':
    J=[j for p,k,i,j in out if k==kind]
    print(kind,'count',len(J),'J mod 9',Counter(j%9 for j in J),' v3(J-2):',sorted(Counter(min(v3(j-2),20) for j in J).items())[:12], ' v3(J-5):',sorted(Counter(min(v3(j-5),20) for j in J).items())[:12])
