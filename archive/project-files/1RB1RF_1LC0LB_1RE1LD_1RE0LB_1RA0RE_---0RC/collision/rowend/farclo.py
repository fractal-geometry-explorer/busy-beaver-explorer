exec(open('exact.py').read())
import itertools, sys
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
ENC={'0':'1000','1':'1001','2':'1011','0*':'0000','1*':'0001','2*':'0011'}
BW=['0111','0011','0001']
Dmax=int(sys.argv[1]); R1=int(sys.argv[2])
Ds=[]
for L in range(Dmax+1):
  for T in itertools.product('012',repeat=L):
    Ds.append(list(T))
    for j in range(1,L):
      if T[j-1]=='0' and all(d=='1' for d in T[:j-1]): T2=list(T); T2[j]+='*'; Ds.append(T2)
def parse_tail(ws):
  # returns None if not in language: D* (mark rule) then optionally '1011' B(4 words of BW) 0110^Z, then trailing 1001 row allowed? 
  i=0; ds=[]
  while i<len(ws) and ws[i] in ('1000','1001','1011','0000','0001','0011'):
    # stop at a '2' followed by 4 block words
    if ws[i]=='1011' and i+4<len(ws)+0 and all(w in BW for w in ws[i+1:i+5]) and (i+5==len(ws) or ws[i+5]=='0110'): break
    ds.append(ws[i]); i+=1
  rest=ws[i:]
  if rest:
    if not(rest[0]=='1011' and all(w in BW for w in rest[1:5]) and all(w=='0110' for w in rest[5:])): return None
  # mark rule on ds
  dec={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
  dd=[dec[w] for w in ds]
  for k,d in enumerate(dd):
    if d.endswith('*'):
      if k==0 or dd[k-1]!='0' or any(x!='1' for x in dd[:k-1]) or sum(x.endswith('*') for x in dd)>1: return None
  return True
from collections import Counter
stats=Counter(); probs=[]
for F in fr:
  for op in (0,4):
    for D in Ds:
      for B in itertools.product(BW,repeat=4):
        for Z in (0,1,3):
          X=F+''.join(ENC[d] for d in D)+'1001'*R1+'1011'+''.join(B)+'0110'*Z
          r=sendx(op,[int(c) for c in X])
          if r[0]!='ok': probs.append((F,op,D,B,Z,r[0])); continue
          s=''.join(map(str,r[1])); s+='0'*((-len(s))%4)
          ws=[s[i:i+4] for i in range(0,len(s),4)]
          f2=''.join(ws[:3]); ok=parse_tail(ws[3:])
          stats[(F,op,f2,bool(ok))]+=1
          if not ok and len(probs)<4000: probs.append((F,op,' '.join(D),' '.join(B),Z,show(r[1])))
for k,v in sorted(stats.items()): print(k,v)
print(len(probs)); 
for p in probs[:30]: print(p)
fc=Counter((p[0],p[1],p[2]) for p in probs)
print(sorted(fc.items()))
