import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import hybrid as hyb
W=['1001','1001100','100110','10011','10010','0']
SI=set(W)
bad=[]; total=0; unres=0
for a,b,c in itertools.product(range(6),repeat=3):
  for g1 in range(1,5):
    for g2 in range(1,5):
      s='1000'*3+W[a]+'1000'*g1+W[b]+'1000'*g2+W[c]+'1000'*40+'1001'+'1000'*40+'1001'
      g0,toks=hyb.norm(s); total+=1
      ok=False
      for n in range(3000):
          r=hyb.sweep(g0,toks)
          if isinstance(r,str): bad.append((W[a],g1,W[b],g2,W[c],r,n)); break
          g0,toks=r
          if toks[0][0]=='1001' and g0==0 and n>0: ok=True; break   # an overflow: the region was carried through
      if not ok and not (bad and bad[-1][:5]==(W[a],g1,W[b],g2,W[c])): unres+=1
print('configs',total,'stopped',len(bad),'no overflow within 3000 sweeps',unres)
for x in bad[:20]: print(x)
