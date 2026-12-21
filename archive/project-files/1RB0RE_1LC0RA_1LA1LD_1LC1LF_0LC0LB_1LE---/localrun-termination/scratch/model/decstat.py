from decomp import trace, nested
from evf import S
import random, collections
rnd=random.Random(11)
NL=[('A',1,1)]+[('B',1,l) for l in range(1,6)]+[('B',2,l) for l in (1,2)]+[('E',2,l) for l in range(1,7)]
for (q,t,l) in NL:
  for y0 in range(0,7):
    sig=collections.Counter()
    for _ in range(60):
        Y=[y0]+[rnd.randint(0,6) for _ in range(rnd.randint(0,5))]
        while Y and Y[-1]==0: Y.pop()
        tr=trace(S.index(q),t,l,Y)
        ev=nested(tr,1,len(tr)-1,1)
        d=[]
        for (s,e,qq,t1,l1,bl1,z) in ev:
            # relate nested (l1,bl1) to Y
            rel='?'
            for k in range(0,3):
                if bl1[k:]==Y[1:] or (not Y[1:] and len(bl1)<=k):
                    rel='l1=%d,pre=%s,Y[1:]'%(l1,bl1[:k]) ; break
                if bl1[k:]==Y:
                    rel='l1=%d,pre=%s,Y'%(l1,bl1[:k]); break
            d.append((s,qq,t1,z,rel))
        sig[tuple(d)]+=1
    print(q,t,l,'Y0=',y0, len(sig), list(sig.items())[:2])
