from ex import *
from s import send as rs,row
import random,collections,sys
from n0 import us,cw
ws=[64543873018+i for i in range(6)]
U={w:us(w) for w in ws}
def run(seed,lo,hi,nd,m=400):
    random.seed(seed)
    t=list(map(int,"110111101101"))
    for d in range(nd): t+=cw[random.randrange(3)]
    t+=row*m+[1]; h=[('start',words(t))]
    for w in ws:
        C,u=U[w]
        for _ in range(C):
            s,t,k=rs('A',t)
            if s not in 'BD': return w,'A',s,h
        t=list(dig(u,R))+t
        n=random.randrange(lo,hi)
        for j in range(n):
            t0=t
            s,t,k=rs('E',t)
            if s not in 'BD': return w,'E',j,s,h+[words(t0)]
        t=list(strip(tuple(t))); h.append((w,n,words(t)))
    return None
if __name__=="__main__":
  lo,hi,nd=map(int,sys.argv[1:4]);c=collections.Counter();show=0
  for sd in range(int(sys.argv[4])):
    r=run(sd,lo,hi,nd)
    if r: 
        c[(r[0],r[1],r[-2])]+=1
        if show<2:
            show+=1
            for x in r[-1]: print(x)
    else: c['ok']+=1
  print(sys.argv[1:],c)
