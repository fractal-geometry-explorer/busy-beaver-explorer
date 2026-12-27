"""For each modulus m, a start pair with the remainders of the machine's own first pair that halts.

The map is that of 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD, family P first; 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE has the
same map with (u, v) = (j, i).  A scheme is a list of moves B and blocks X_c = S^(A + c); A depends on m only.
lean/AnyModulus.lean proves that these two schemes work for every m; this script runs the orbits.  About 10 s.
"""
from math import gcd
def true_next(J,u,v):
    if u-v in(0,1): return None
    return (J,3*u+2+J,v-u-1) if u<v else (1-J,3*v+3+2*J,u-v-2)
def word(sch,m):
    M=4*m; seen={}; x=1%M; i=0
    while x not in seen: seen[x]=i; x=x*3%M; i+=1
    p=i-seen[x]; i0=seen[x]; L=p*M//gcd(p,M); a=L*((i0+8)//L+1)
    w=''
    for s in sch: w+= s if s in'SB' else 'S'*(a+int(s[1:]))
    return w,a
def solve(w,u0,v0,m):
    # f = u-v after w as linear form al*u+be*v+ga (backwards)
    J=0; Js=[]
    for c in w: Js.append(J); J^= c=='B'
    al,be,ga=1,-1,0; p,q=1,1
    for c,j in zip(w[::-1],Js[::-1]):
        if c=='S': al,be,ga=3*al-be,be,ga+al*(2+j)-be; p,q=p,3*q+p   # direction times 3
        else: al,be,ga=be,3*al-be,ga+al*(3+2*j)-2*be; p,q=3*q+p,p
        g=gcd(p,q); p//=g;q//=g
    r=al*u0+be*v0+ga
    for t in(0,1):
        if (r-t)%m==0:
            k=(t-r)//m; g,x,y=eg(al,be); assert g==1
            x*=k;y*=k; assert al*p+be*q==0
            n=max(0,-(u0+m*x)//(m*p),-(v0+m*y)//(m*q))+2
            return u0+m*(x+n*p),v0+m*(y+n*q)
    return None
def eg(a,b):
    x0,y0,x1,y1=1,0,0,1
    while b: k=a//b; a,b,x0,y0,x1,y1=b,a-k*b,x1,y1,x0-k*x1,y0-k*y1
    return (a,x0,y0) if a>0 else (-a,-x0,-y0)
def check(sch,u0,v0,ms):
    best=0
    for m in ms:
        w,a=word(sch,m); z=solve(w,u0,v0,m); assert z,(m,'no residue hit')
        u,v=z; assert (u-u0)%m==0==(v-v0)%m; J=0;n=0
        while True:
            t=true_next(J,u,v)
            if t is None: break
            J,u,v=t;n+=1
        assert n==len(w),(m,n,len(w)); best=max(best,n)
    return best
if __name__ == "__main__":
    for name, scheme, start in (
            ("1RB1RC, start (u, v) = (3, 0)", "X0 B B X0 B X-2 B X-3 B X-2", (3, 0)),
            ("1RB1RB, start (j, i) = (1, 3)", "X-1 B X-2 B B B X-3 B X-1 B X0", (1, 3))):
        longest = check(scheme.split(), *start, range(1, 41))
        print(name, "- moduli 1 to 40: a halting pair for each, longest orbit", longest, "rounds")
