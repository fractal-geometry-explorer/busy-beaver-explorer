from vfun import *
import random,re,sys
def G(X):
  e,o=V(X,pad=200000,maxsteps=10**9); assert e=='C'; return '0'+o
def step4(Y,m=12):
  x='0110'*m+'0011'+Y
  for i in range(4): x=G(x).rstrip('0')
  x=x[5:]; mA=re.match(r'^((0110)*)0011(.*)$',x); return mA.group(3)
random.seed(1)
for t in range(6):
  Y=''.join(random.choice(['0110','0010','1100']) for _ in range(random.randint(1,6)))
  Y2=step4(Y)
  # search j with Vc^j(Y)==Y2
  s=Y;found=None
  for j in range(1,70000):
    s=Vc(s)
    if s.rstrip('0')==Y2.rstrip('0'): found=j;break
  print(Y,'->',Y2,'j=',found)
