# Laurent polynomials in X = 4^n with an extra linear symbol Y: dict {(eX,eY): Fraction}
from fractions import Fraction as Fr
class P:
    def __init__(s,d=None):
        s.d={k:v for k,v in (d or {}).items() if v!=0}
    @staticmethod
    def c(a): return P({(0,0):Fr(a)})
    def __add__(s,o):
        o=o if isinstance(o,P) else P.c(o); d=dict(s.d)
        for k,v in o.d.items(): d[k]=d.get(k,0)+v
        return P(d)
    __radd__=__add__
    def __neg__(s): return P({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-(o if isinstance(o,P) else P.c(o)))
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        o=o if isinstance(o,P) else P.c(o); d={}
        for (a,b),v in s.d.items():
            for (c,e),w in o.d.items():
                d[(a+c,b+e)]=d.get((a+c,b+e),0)+v*w
        return P(d)
    __rmul__=__mul__
    def ev(s,X,Y=0): return sum(v*Fr(X)**a*Fr(Y)**b for (a,b),v in s.d.items())
    def __repr__(s): return ' + '.join('%s*X^%d*Y^%d'%(v,a,b) for (a,b),v in sorted(s.d.items(),reverse=True))
X=P({(1,0):Fr(1)}); Y=P({(0,1):Fr(1)}); Xi=P({(-1,0):Fr(1)})
def Mn(c):   # M(n+c) = (2*4^(n+c+1)-5)/3
    return (2*4**(c+1)*X-5)*Fr(1,3) if c>=-1 else None
# type A transition at level n: v = M(n) - Y; q-chain k = n-1..2 (N = n-2 markers); T; irregular lead R fits.
# geoV closed form: v_N = 4^N v + 4^(N+K)*(16/15)*(1-16^-N) - (4^(N+1)-4)/3 with K = n-1, N = n-2
v=Mn(0)-Y
four_N=X*Fr(1,16); four_NK=X*X*Fr(1,64); sixteen_mN=Xi*Xi*256
vq=four_N*v + four_NK*Fr(16,15)*(1-sixteen_mN) - (4*four_N-4)*Fr(1,3)
vT=64*vq+208
print('v after q-chain+T (length 2n+1):',vT)
# irregular lead R (even): v -> 4(vT + R/2), length 2n+2; require y = M(2n+2) - 4(vT+R/2) = y0
y0=P.c(145)
Rh=(Mn(2)*1 if False else None)
M2n2=(2*4**3*X*X*Fr(1,1)-5)*Fr(1,3)   # M(2n+2) = (2*4^(2n+3)-5)/3 = (128 X^2 - 5)/3
R=2*((M2n2-y0)*Fr(1,4)-vT)
print('R =',R)
n=16; Xn=4**n; Yn=13851269553
print('vT numeric', vT.ev(Xn,Yn), ' R numeric', R.ev(Xn,Yn))

# W' block across the type-A transition (cell count; the 6 zeros under TREST are not separately counted)
Mn0=(8*X-5)*Fr(1,3)
Ip=(Mn0-Y)*Fr(1,4)-Mn0+3*X
Rl=R+5
block=2*Ip+6+(2*X-32)*Fr(1,3)+23+Rl+10+2*y0-16
print('block A =',block)
print('block numeric', block.ev(4**16,13851269553))
