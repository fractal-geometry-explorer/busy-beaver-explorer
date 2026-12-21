from absrle import *
from absm import step
import random
random.seed(1); ok=tot=0; bad=[]
for trial in range(300):
  P=random.choice([[(0,5,4)],[(1,5,4)],[('Y',7)],[(1,1,1)],['M'],[(0,3,1)],[]])
  V=random.randint(1,4)
  U=[(1,random.randint(2,5),random.randint(1,4)) for _ in range(random.randint(0,2))]
  X=(1,random.randint(2,5),random.randint(1,4))
  S=[(1,random.randint(2,5),random.randint(1,4)) for _ in range(random.randint(0,2))]
  a=random.randint(1,5); b=random.randint(1,5)
  st=(P+[(1,1,V)]+U+[X,'M']+S,a,b)
  try: r=step(*st)
  except Exception as e: bad.append((st,'NI',e)); continue
  real=oracle(*st); tot+=1
  if real==toks(*r[:3]): ok+=1
  else: bad.append((st,r))
print(ok,tot,len(bad)); [print(x) for x in bad[:8]]
