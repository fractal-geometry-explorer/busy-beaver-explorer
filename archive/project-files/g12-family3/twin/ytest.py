import sys,re,random; sys.setrecursionlimit(100000)
from calc2 import VB,VA,Halt
C='(?:0110|0010|1100)*'
def m(rx,Z): Z=Z.rstrip('0'); return any(re.fullmatch(rx,Z+'0'*i) for i in range(5))
CW=['0110','0010','1100']
random.seed(3); stats={}
for i in range(60):
  W=''.join(random.choice(CW) for _ in range(random.randrange(30,45)))
  x=VB('110'+VB(W)); n=1; res=[]
  for k in range(1,2047):
    if m('1100'+C,x): res.append(k)
    x=VB(x)
  ok=m('1100'+C,x)
  stats[ok]=stats.get(ok,0)+1
  if not ok and stats[ok]<4: print('FAIL',W,x[:60])
  if i<5: print(W,'first 1100C at',res[:5])
print(stats)
