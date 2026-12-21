from rec import Fq, S
import itertools, random
rnd=random.Random(7)
tests=[]
for _ in range(400):
    Y=[rnd.randint(0,6) for _ in range(rnd.randint(1,7))]
    if Y[-1]==0: Y[-1]=1
    tests.append(Y)
def chain(r,t,e):
    if not isinstance(r,tuple): return r
    q,l,Y=r
    if l+e<1: return 'bad'
    return Fq(q,t,l+e,Y)
NL=[('A',1,1)]+[('B',1,l) for l in range(1,6)]+[('B',2,l) for l in (1,2)]+[('E',2,l) for l in range(1,7)]
for (q,t,l) in NL:
  for y0 in range(0,7):
    ts=[[y0]+Y[1:] for Y in tests]
    found=[]
    for q1 in S:
      for t1 in (1,2):
        for d in (-2,-1,0,1,2):
          if y0+d<0: continue
          for t2 in (1,2):
            for e in (-1,0,1):
              ok=True
              for Y in ts[:60]:
                a=Fq(q,t,l,Y); b=chain(Fq(q1,t1,y0+d,Y[1:]),t2,e)
                if a!=b: ok=False; break
              if ok: found.append((q1,t1,'Y0%+d'%d,'then t',t2,'l%+d'%e))
    print(q,t,l,'Y0=',y0, found[:2] if found else 'NONE')
