exec(open('exact.py').read())
import itertools,sys
from collections import Counter
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
BW=['0111','0011','0001']
res=Counter(); ex={}
for F in fr:
  for pre in (['1011','1000','1001','1001','1001'],['1011','1001','1001','1001','1001'],['1000','1001','1001','1001','1001'],['1011','1000','1001','1011','1000','1001','1001','1001']):
    for B in itertools.product(BW,repeat=4):
        X=[int(c) for c in F+'1001'*2+''.join(pre)+'1011'+''.join(B)+'0110'*6]
        for n in range(int(sys.argv[1]) if len(sys.argv)>1 else 300):
          r=sendx(4,X)
          if r[0]!='ok': break
          X=r[1]
        s=show(X).split()
        i=3
        while s[i].startswith('1'): i+=1
        far=s[i:]
        kind=('ok' if far[0]=='2' and all(w in ('[0111]','2*','1*') for w in far[1:5]) and all(w=='[0110]' for w in far[5:]) else 'other')
        if r[0]!='ok': kind='FAIL '+r[0]
        res[(kind,' '.join(pre))]+=1
        if kind!='ok': ex.setdefault((kind,' '.join(pre)),(F,B,' '.join(s[:3]+far)))
print(res)
for k,v in ex.items(): print(k,v)
