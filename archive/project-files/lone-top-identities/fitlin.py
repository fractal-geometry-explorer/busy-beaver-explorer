from fractions import Fraction as F
def solve(A,b):
    n=len(A); M=[[F(x) for x in row]+[F(bb)] for row,bb in zip(A,b)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]/M[c][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [M[i][n]/M[i][i] for i in range(n)]
def fit(rows, basis, use):
    sol=solve([basis(r) for r in rows[:use]],[r[-1] for r in rows[:use]])
    res=[sum(s*x for s,x in zip(sol,basis(r)))-r[-1] for r in rows]
    return sol,res
