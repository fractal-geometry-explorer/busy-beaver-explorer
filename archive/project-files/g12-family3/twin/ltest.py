import sys,re,random; sys.setrecursionlimit(100000)
from calc2 import VB,VA,Halt
C='(?:0110|0010|1100)*';Cp='(?:0110|0010|1100)+';J='(?:011|001|000|010|110)'
N=f'{C}(?:{J}{C})?'; NC=f'(?:{C}|{Cp}{J}{C})'; L=f'(?:{NC}|0{N})'
def m(rx,Z): Z=Z.rstrip('0'); return any(re.fullmatch(rx,Z+'0'*i) for i in range(5))
CW=['0110','0010','1100'];J3=['011','001','000','010','110']
def rc(n): return ''.join(random.choice(CW) for _ in range(n))
def rL():
  t=random.randrange(3)
  if t==0: return rc(random.randrange(8))
  if t==1: return rc(random.randrange(1,6))+random.choice(J3)+rc(random.randrange(6))
  return '0'+(rc(random.randrange(5))+(random.choice(J3)+rc(random.randrange(5)) if random.random()<.6 else ''))
random.seed(1);bad=0
fn={'A':VA,'B':VB}[sys.argv[1]]
for i in range(20000):
  w=rL()
  try: r=fn(w)
  except Halt as h: print('HALT',w,h);bad+=1;continue
  if not m(L,r): bad+=1; print('OUT',w,r.rstrip('0')) if bad<10 else None
print('bad',bad)
