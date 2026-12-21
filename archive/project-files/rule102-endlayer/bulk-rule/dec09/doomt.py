from load import *
import itertools, sys
M=FastModel(MACHINES[0])
def doomed(t,D):
    fr={t}
    for d in range(D):
        nf=set()
        for u in fr:
            U=M.G(u)
            if isinstance(U,str): return (d,U,fmt(u))
            for y in (0,1):
                v=split(U,y)
                if (1,0) in v: nf.add(v)
        fr=nf
    return None
for front in ['2','6','4','3_0 2','3_0 4','3_2','1 2','1 3_2','1 3_0 2']:
  for W in ['3 5 1 1_0 1$','7 1 1 1_0 1$','3 1 1 1_0 1$']:
    bad=0;tot=0;ex=None
    for n in range(0,5):
      for sea in itertools.product([1,3,5,7],repeat=n):
        t=parse(front+' '+' '.join(map(str,sea))+' '+W)
        r=doomed(t,6); tot+=1
        if r: bad+=1; ex=ex or (fmt(t),r)
    print(front,'|',W,bad,'/',tot,ex)
