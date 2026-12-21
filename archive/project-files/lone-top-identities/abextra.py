# synthetic-seed extrapolation of the 69-type regime at any level: lower A-size n, filling size 2n+1
import sys; sys.path.insert(0,'.')
from absim import make
from fractions import Fraction as F
def go(n, m0=3):
    S=make(n); X=S['X']; U=S['U']; Np=S['Np']; Xl=4**n; N=2*n
    def ylead(m):  # section 7 closed form with C = 0 (A passes)
        return int(N + F(240*Xl-12,19)*U[m-1] + F(Xl*(1747-384*n),76) - F(144*n+967,152))
    kind='A'; m=m0; land=ylead(m); P=[0]
    closest=(9,None); lens=[]; why=None
    for p in range(10*n):
        es,why=S['step'](kind,land,P)
        ws=list(P)+([-2,-(X//4)-2] if kind=='A' else [])
        if es and len(es)<len(ws):
            u=4*es[-1]-3*ws[len(es)]; d=abs(u-X)/X
            if d<closest[0]: closest=(d,p,kind,len(es))
        lens.append(len(es))
        if not es: break
        land=-3*land+S['D'](kind,m); kind='B' if kind=='A' else 'A'; m+=1; P=es
    return closest, lens, why
for n in map(int, sys.argv[1:]):
    c,lens,why=go(n)
    print('n',n,'filling size',2*n+1,'passes',len(lens),'max len',max(lens),'end:',why,'closest', c, 'lens', lens[:8])
