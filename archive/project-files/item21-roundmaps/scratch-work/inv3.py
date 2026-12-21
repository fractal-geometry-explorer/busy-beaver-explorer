import random
from T3 import T
def Inv(s):
    if s[0]=='A': return True
    if s[0]=='halt': return True
    _,a,cs=s; k=len(cs); c1=cs[0]
    if any(c%4 for c in cs[2:]): return False
    if k>=2 and (cs[1]-2*c1)%4: return False
    if a%2==1: return (c1-a-1)%4==0
    if k>=2: return (c1-a)%4 in (0,1)
    return ((a%4),(c1%4)) not in ((0,3),(2,0))
def rand_inv(lo=0,hi=200,kmax=6):
    while True:
        k=random.randint(1,kmax); a=random.randint(lo,hi); cs=tuple(random.randint(lo,hi) for _ in range(k))
        s=('S',a,cs)
        if Inv(s): return s
if __name__=='__main__':
    random.seed(1); bad=0
    for i in range(200000):
        s=rand_inv(6,400)
        try: t=T(s)
        except AssertionError: print('uncovered',s); bad+=1; continue
        if not Inv(t): print('breaks',s,t); bad+=1
        if bad>10: break
    print('bad',bad)
    for i in range(2000):
        a=random.randint(6,400)
        t=T(('A',a))
        if not Inv(t): print('A breaks',a,t)
