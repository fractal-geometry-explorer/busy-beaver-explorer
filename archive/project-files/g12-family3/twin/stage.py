from vfun import *
import random,re
def G(X):
  e,o=V(X); assert e=='C',(X,e); return '0'+o
Cre=re.compile(r'^(0110|0010|1100)*0*$')
def form(X):
  m=re.match(r'^((0110)*)0011(.*)$',X)
  if m and Cre.match(m.group(3)): return ('A',len(m.group(1))//4,m.group(3))
  return None
random.seed(1)
for trial in range(12):
  m=random.randint(1,4);Y=''.join(random.choice(['0110','0010','1100']) for _ in range(random.randint(0,5)))
  X='0110'*m+'0011'+Y
  x=X
  for i in range(4): x=G(x)
  assert x.startswith('00110'),x
  x2=x[5:]
  print(m,Y,'->',form(x2) or x2)
