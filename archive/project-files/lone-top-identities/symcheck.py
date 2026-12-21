# symbolic check of the lockstep algebra (X = 4^n treated as a free symbol)
from sympy import symbols, simplify, expand
X,n,u,JB,J,yend,y0=symbols('X n u J_B J y_end y0')
# A round: after overflow i at level n-1 with u = 4^n - J_A ; marker -> y = 4u+5 at n
# A block i->i+1 (T + 2c - 4n + 1, T = 4n-7+2J_A + 6, c = 4u+5):
blockA = (4*n-7+2*(X-u)+6) + 2*(4*u+5) - 4*n + 1
assert expand(blockA - (2*X+6*u+10))==0
# B reads blockA at level n-1 from y_B = 4^n - u + 2n - 4 (P1): incs = blockA/2
JB1 = blockA/2 - (X-u+2*n-4)
assert expand(JB1 - (4*u+9-2*n))==0
# B after marker: y = 4(4^(n-1) - JB1) + 5 = X - 4 JB1 + 5 ;  P1 for next index needs u' = 4*JB1 + 2n - 9
uprime_P1 = 4*JB1 + 2*n - 9
# B block (level n-1): T=4(n-1)-7+2JB + 6, c = y_B'= X - 4JB + 5 (from previous...) ; written block i->i+1:
blockB = (4*(n-1)-7+2*JB+6) + 2*(X-4*JB+5) - 4*(n-1) + 1
assert expand(blockB - (2*X-6*JB+10))==0
# A reads blockB(JB = JB1) from y = 4u+5 at level n:  J_A' = blockB/2 - (4u+5), u' = X - J_A'
uprime_A = X - (blockB.subs(JB,JB1)/2 - (4*u+5))
print('u_next (A reading B) =', expand(uprime_A), '  P1 needs', expand(uprime_P1), ' equal:', expand(uprime_A-uprime_P1)==0)
# first entries: B first overflow J_B(1) = 2(n-1)+17 -> u_1 = 4 J_B(1) + 2n - 9
print('u_1 =', expand(4*(2*(n-1)+17)+2*n-9))
# identities (b),(c) <=> (d): cells
np_=symbols('np')   # A-size of the lower level
T_arr = 4*np_-7+2*J+6 + 4*(np_-2) + 29   # + sum 2*4^k (k=2..np-1), cancels against Z2(np-1)
exh = 2*yend + 12 + 8          # minus the same q-chain sum
N=2*np_+1
c_cond = expand((T_arr + 2*y0 - 4*N + 1 - exh - 6) - (2*y0 - 2*N + 1))
print('(c) <=> 0 =', c_cond, '  with y_end = J + 2np - 4:', expand(c_cond.subs(yend, J+2*np_-4)))
