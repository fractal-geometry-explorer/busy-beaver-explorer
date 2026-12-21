import sys,re,random; sys.setrecursionlimit(100000)
from calc2 import VB,VA,Halt
C='(?:0110|0010|1100)*';J='(?:011|001|000|010|110)'
N=f'{C}(?:{J}{C})?'
def m(rx,Z): Z=Z.rstrip('0'); return any(re.fullmatch(rx,Z+'0'*i) for i in range(5))
CW=['0110','0010','1100'];J3=['011','001','000','010','110']
def rc(n): return ''.join(random.choice(CW) for _ in range(n))
def rN(): return rc(random.randrange(7))+(random.choice(J3)+rc(random.randrange(6)) if random.random()<.5 else '')
random.seed(2)
for name,gen,fn,tgt in [('VB 110C->N',lambda: '110'+rc(random.randrange(9)),VB,N),('VB 110N->N',lambda:'110'+rN(),VB,N),
   ('VA 1100C->0110N',lambda:'1100'+rc(random.randrange(9)),VA,'0110'+N),('VA 1100N->0110N',lambda:'1100'+rN(),VA,'0110'+N),
   ('VA 0110N->0N',lambda:'0110'+rN(),VA,'0'+N)]:
  bad=0;ex=None
  for i in range(5000):
    w=gen()
    try: r=fn(w)
    except Halt: bad+=1;ex=ex or ('H',w);continue
    if not m(tgt,r): bad+=1;ex=ex or (w,r.rstrip('0'))
  print(name,bad,ex)
