import sys, random
sys.path.insert(0,'/tmp/odo/f05py')
import cf
def parse(m):
    t=[]
    for g in m.split('_'):
        row=[]
        for y in (0,1):
            s=g[3*y:3*y+3]
            row.append(None if s[2]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65))
        t.append(row)
    return t
def enc(l):
    c=[0]
    for b in l: c+= [1,0]*b+[1]
    return c
def visit(m,l,maxn=10**8):
    T=parse(m); tape=[0]*2+enc(l)+[0]*50; p=2; q=0; n=0; e1=0; bad=[]
    while p>=2:
        if p>=len(tape)-2: tape+= [0]*1000
        y=tape[p]; tr=T[q][y]
        if tr is None: return ('HALT',n)
        if q==4 and y==1:
            e1+=1
            if tape[p+1]==1: bad.append(n)
        tape[p],d,q=tr; p+=d; n+=1
        if n>maxn: return ('long',n)
    return q,n,e1,bad,tape[2:]
m1='1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---'
m3a='1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---'
random.seed(1)
rows=[]
for trial in range(400):
    k=random.randint(1,4)
    l=[random.randrange(7,40)|1]+[random.randrange(2+18*5**(i-1) if i<k-1 else 2, 2+18*5**(i-1)+60 if i<k-1 else 60)&~1 for i in range(1,k)]
    if k>1 and l[-1]<2: l[-1]=2
    if not cf.clean(l): continue
    r1=visit(m1,l); r3=visit(m3a,l)
    X=cf.go(l)
    exp=[0,0]+enc(X)[1:]
    t1=r1[4]; t3=r3[4]
    strip=lambda t: t[:max(i for i,c in enumerate(t) if c)+1]
    assert r1[0]==1 and r3[0]==1, (l,r1[:2],r3[:2])
    assert strip(t1)==strip(t3), l
    # family claim: exit B with prefix 00 then enc(X)
    assert r1[1]==cf.steps(l)+1, (l, r1[1], cf.steps(l))
    assert not r3[3] and not r1[3]
    assert r3[1]==r1[1]+2*r1[2], l
    rows.append((k,l,r1[2],r1[1]))
print(len(rows),'clean visits agree; E1 never has a 1 on its right')
# fit E1 count = sum c_i b_i + K_k
import fractions
for k in range(1,5):
    R=[(l,e) for kk,l,e,_ in rows if kk==k]
    # solve least squares exactly via sympy-free method: try c_i = guess from differences
    import numpy as np
    A=np.array([list(l)+[1] for l,e in R],float); b=np.array([e for l,e in R],float)
    sol=np.linalg.lstsq(A,b,rcond=None)[0]; print(k,len(R),np.round(sol,6), 'maxerr',abs(A@sol-b).max())
