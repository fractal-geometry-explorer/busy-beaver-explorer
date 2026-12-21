import sys,re; sys.setrecursionlimit(100000)
from calc2 import VB
C='(?:0110|0010|1100)*'
def m(rx,Z): Z=Z.rstrip('0'); return any(re.fullmatch(rx,Z+'0'*i) for i in range(5))
for r in (17,21,25):
  t=open(f'tapeA{r}.txt').read().strip()
  while t.startswith('00110'): t=t[5:]
  Y=t[52:].rstrip('0'); Y+='0'*((-len(Y))%4); W=Y[4:]
  x=VB('110'+VB(W))
  for k in range(1,2047):
    if m('1100'+C,x): break
    x=VB(x)
  print(r,len(Y),'reach k',k, x[:50])
