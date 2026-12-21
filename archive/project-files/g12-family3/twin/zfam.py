from vfun import *
import random,re,collections
W=('0110','0010','1100')
def isC(s):
  s=s.rstrip('0')
  for i in range(0,len(s),4):
    w=s[i:i+4].ljust(4,'0')
    if w not in W: return False
  return True
def split(s):
  # max a: s[:4a] in C words; then min junction len j so that s[4a+j:] in C with (4a+j)%4==3
  s=s.rstrip('0')
  best=None
  a=0
  while 4*a+4<=len(s) and s[4*a:4*a+4] in W: a+=1
  for aa in range(a,-1,-1):
    for j in range(0,12):
      st=4*aa+j
      if st%4==3 and isC(s[st:]):
        if best is None or j<best[1]: best=(aa,j,s[4*aa:st])
  return best
random.seed(2)
J=collections.Counter()
for t in range(60):
  Y=''.join(random.choice(W) for _ in range(random.randint(2,10)))
  s='011'+Y
  for j in range(300):
    sp=split(s)
    J[sp[2] if sp else None]+=1
    e,s=V(s)
print(J.most_common(40))
