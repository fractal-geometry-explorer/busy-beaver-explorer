from vfun import *
import random,re,sys
Cre=re.compile(r'^(0110|0010|1100)*(0|01|011|0110|001|0010|1|11|110|1100)?$')
def G(X):
  e,o=V(X,pad=200000,maxsteps=10**9); assert e=='C',(e,X[:50]); return '0'+o
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 7)
m=int(sys.argv[2]) if len(sys.argv)>2 else 12
ok=bad=0
for t in range(int(sys.argv[3]) if len(sys.argv)>3 else 30):
  Y=''.join(random.choice(['0110','0010','1100']) for _ in range(random.randint(0,int(sys.argv[4]) if len(sys.argv)>4 else 12)))
  X='0110'*m+'0011'+Y;x=X
  for i in range(4): x=G(x).rstrip('0')
  if not x.startswith('00110'): print('noP',x[:60]);bad+=1;continue
  x=x[5:]
  mA=re.match(r'^((0110)*)0011(.*)$',x)
  if mA and Cre.match(mA.group(3)): ok+=1; print(len(mA.group(1))//4, Y,'->',mA.group(3)[:60])
  else: bad+=1; print('BAD',Y,'->',x[:80])
print(ok,bad)
