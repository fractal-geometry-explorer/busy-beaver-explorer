import random
def d2(x): return x//2
def b2n(b): return 1 if b else 0
def incN(ps):
    if not ps: return None
    b,M=ps[0]
    if not b: return [(True,M-1)]+ps[1:]
    r=incN(ps[1:])
    return None if r is None else [(False,M)]+r
def bump(d,ps): return [(ps[0][0],ps[0][1]+d)]+ps[1:] if ps else []
def chain(ps):
    b,M=ps[0]; return 6*M+4+(chain(ps[1:]) if b else 0)
def physcost(ps,top):
    # physical n0, lv
    n0=ps[0][1]+b2n(ps[0][0]); lv=[]
    for j in range(len(ps)):
        b=ps[j][0]
        n = top-b2n(b) if j==len(ps)-1 else ps[j+1][1]+b2n(ps[j+1][0])-b2n(b)
        lv.append((b,n))
    i=0; s=n0
    while lv[i][0]: i+=1; s+=lv[i-1][1] if False else 0
    # i = index of lowest 0 bit (0-based); counters crossed n0..n_i (physical n_1..n_i are lv[0..i-1])
    s=n0+sum(lv[j][1] for j in range(i))
    return 6*s+4*(i+1)+11
def Q(n): m=n//2; return m*(m-1) if n%2==0 else m*m
def Gsub(V,ps):
    if not ps: return 0
    b,M=ps[0]
    return V*(6*(M+b2n(b))+4)-6*Q(V+b2n(b)+1)+Gsub(d2(V+b2n(b)),ps[1:])
def J(V,ps): return 11*V+6*V*(V-1)+Gsub(V,ps)
random.seed(1)
for t in range(3000):
    k=random.randint(1,6)
    ps=[(random.random()<.5,random.randint(2000,5000)) for _ in range(k)]
    top=random.randint(50,90)
    ps[-1]=(False,ps[-1][1])
    V=random.randint(0,(1<<(k-1))-1); tot=0; cur=ps
    for v in range(V):
        assert 11+chain(cur)==physcost(cur,top)
        tot+=11+chain(cur); cur=incN(bump(2,cur)); assert cur
    assert tot==J(V,ps),(ps,V,tot,J(V,ps))
print("ok")
