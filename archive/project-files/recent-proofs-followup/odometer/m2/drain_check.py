import random, copy
import m2exec as m
def naive(s):
    n=0
    while True:
        j=next((i for i,b in enumerate(s.bits) if b),None)
        if j is None or s.x<1 or any(y<1 for y in s.ys[:j+1]): return n
        s.steps+=6*(s.x+sum(s.ys[:j]))+10
        for i in range(j): s.bits[i]=1
        s.bits[j]=0; s.ys[j]-=1; s.x+=2; s.pos-=2; n+=1
random.seed(3); bad=0
for t in range(3000):
    k=random.randint(1,12)
    bits=[random.randint(0,1) for _ in range(k)]
    ys=[random.choice([0,random.randint(1,3),random.randint(1,40),random.randint(1,3000)]) for _ in range(k)]
    a=m.St(random.randint(1,50),list(bits),list(ys)); b=copy.deepcopy(a)
    n1=m.drain(a); n2=naive(b)
    if (n1,a.x,a.bits,a.ys,a.steps,a.pos)!=(n2,b.x,b.bits,b.ys,b.steps,b.pos):
        bad+=1
        if bad<4: print('DIFF',bits,ys,n1,n2)
print('3000 random states: drain == iterated single decrements:', bad==0)
