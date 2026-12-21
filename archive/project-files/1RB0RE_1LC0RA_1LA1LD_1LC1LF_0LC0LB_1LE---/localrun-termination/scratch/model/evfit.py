from evf import F
import random, collections
rnd=random.Random(3)
def fit(q,t,l,trials=60):
    """try forms: out = (q2, l2, P + Y) or (q2,l2,P + [Y0+c] + Y[1:])"""
    forms=collections.Counter(); outs=[]
    for _ in range(trials):
        Y=[rnd.randint(0,8) for _ in range(rnd.randint(1,6))]
        if Y[-1]==0: Y[-1]=1
        r,n,reach=F(q,t,l,Y)
        if not isinstance(r,tuple): forms[(r,)]+=1; continue
        q2,l2,Y2=r
        f=None
        for k in range(0,6):
            if Y2[k:]==Y and len(Y2)>=k: f=(q2,l2,'P',tuple(Y2[:k]),'Y'); break
        if f is None:
            for k in range(0,6):
                if len(Y2)>k and Y2[k+1:]==Y[1:]:
                    f=(q2,l2,'P',tuple(Y2[:k]),'Y0%+d'%(Y2[k]-Y[0]),'Y[1:]'); break
        forms[f]+=1
    return forms
S='ABCDEF'
for q in range(6):
  for t in (1,2):
    for l in range(1,13):
      fm=fit(q,t,l)
      if len(fm)==1 and None not in fm: print(S[q],t,l,list(fm)[0])
      else: print(S[q],t,l,'MIXED',len(fm),list(fm.items())[:2])
