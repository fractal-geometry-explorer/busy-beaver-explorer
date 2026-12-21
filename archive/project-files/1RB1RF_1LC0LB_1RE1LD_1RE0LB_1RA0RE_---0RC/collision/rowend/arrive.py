exec(open('exact.py').read())
import itertools
from collections import Counter
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
BW=['0111','0011','0001']
res=Counter(); bad=[]
def form(X):
    s=''.join(map(str,X)); s+='0'*((-len(s))%4)
    ws=[s[i:i+4] for i in range(12,len(s),4)]
    i=0
    while i<len(ws) and ws[i]=='1001': i+=1
    r=ws[i:]
    if len(r)>=5 and r[0]=='1011' and all(w in BW for w in r[1:5]) and all(w=='0110' for w in r[5:]): return 'clean',i,len(r)-5
    return None
for F in fr:
  for j in range(4):
    for pre in (['1011','1000'],['1011','1000','1001','1011','1000'],['1000','1001'],['1011','1001']):
      for B in itertools.product(BW,repeat=4):
        X=[int(c) for c in F+'1001'*2+''.join(pre)+'1001'*j+'1011'+''.join(B)+'0110']
        ok=None
        for n in range(400):
          r=sendx(4,X)
          if r[0]!='ok': ok=('fail',r[0],n); break
          X=r[1]
          f=form(X)
          if f: ok=('clean',n); break
        res[(ok[0] if ok else 'unsettled', ' '.join(pre))]+=1
        if not ok or ok[0]!='clean':
          if len(bad)<10: bad.append((F,j,pre,B,ok,show(X)))
print(res)
for b in bad: print(b)
