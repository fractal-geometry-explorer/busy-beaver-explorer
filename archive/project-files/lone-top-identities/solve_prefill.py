# derive the pre-fill lead offset in closed form from the recurrences (rec3.py verified them exactly)
from sympy import symbols, Rational as R, simplify, expand, solve, Sum, factor
X,n,a,v=symbols('X n a v')    # X = 4^n ; u_m = a*16^m + c0 written via v = 16^m
c0=(6*n-27)/R(15)
u=lambda s: a*v*16**s + c0          # u_{m+s}
N=2*n
# sum_{k=2}^{n-2} (2*4^k+4) = 2*(4^(n-1)-16)/3 + 4(n-3);  Z2(n-1)/2 = 6 + (4^n - 16)/3 - 16/3*0 ... compute: Z2(m)=12+sum_{k=2}^m 2*4^k
qsum = 2*(X/4-16)/3 + 4*(n-3)
CT = (4*n-7+6+qsum+29)/2
Z2half = (12 + 2*(X-16)/3)/2           # Z2(n-1)/2 = 6 + sum_{k=2}^{n-1} 4^k = 6 + (4^n-16)/3
def J(s): return X/4 - 6 - 4*u(s)
def exh_half(s): return (X - u(s) + 2*n - 4) + Z2half + 4     # shortener list length = m+s
def D(sp, sq, const):   # pass p (list m+sp) -> pass p+1 (list m+sq), shortener list m+sq
    return 4*X*16*(u(sq)-u(sp))/1 * 0 + X*16*(u(sq)-u(sp)) - (J(sp)+CT) + exh_half(sq) + 2*N - const
# 4^(n+2) = 16 X
DB = D(0,1,14); DA = D(1,2,3)
# y_odd(m+2) = 9 y_odd(m) - 3 DB + DA ; try y_odd = N + Acoef*u(0) + Bc  (+ homogeneous C*3^m)
Ac,Bc=symbols('Ac Bc')
yo = lambda s: N + Ac*u(s) + Bc
eq = expand(yo(2) - (9*yo(0) - 3*DB + DA))
sol = solve([eq.coeff(v,1), eq.coeff(v,0)],[Ac,Bc],dict=True)[0]
print('A =',factor(sol[Ac]),'  B =',expand(sol[Bc]))
