import random,sys
exec(open('send1.py').read())
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
A=['1000','1001','1011']; Am=['0000','0001','0011']
random.seed(1)
for F in fr:
  for st in (0,4):
    bad=set(); third=set()
    for trial in range(400):
      L=random.randint(0,6); T=[random.choice(A) for _ in range(L)]
      if L and random.random()<0.5: j=random.randrange(L); T[j]=Am[A.index(T[j])]
      X=[int(c) for c in F+''.join(T)]
      r=send(st,X)
      d=' '.join(DEC[w] for w in T)
      if r[0]!='B': bad.add(d)
      elif ''.join(map(str,r[2][:12]))!=  {('110011001101',0):'110011001101'}.get((F,st),''.join(map(str,r[2][:12]))): third.add(d)
    if bad: print(F,st,'BAD',sorted(bad,key=len)[:8])
    if third: print(F,st,'3rd',sorted(third,key=len)[:8])
