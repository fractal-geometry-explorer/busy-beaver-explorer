import random,sys
exec(open('send1.py').read())
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
A=['1000','1001','1011']; Am=['0000','0001','0011']
random.seed(1)
from collections import defaultdict
res=defaultdict(set)
for F in fr:
  for st in (0,4):
    for trial in range(300):
      L=random.randint(0,10); T=[random.choice(A) for _ in range(L)]
      if L and random.random()<0.5: j=random.randrange(L); T[j]=Am[A.index(T[j])]
      X=[int(c) for c in F+''.join(T)]
      r=send(st,X)
      if len(r)<3: res[(F,st)].add(r); continue
      res[(F,st)].add((r[0],r[1],''.join(map(str,r[2][:12]))))
for k,v in res.items(): print(k,len(v),sorted(v)[:4])
