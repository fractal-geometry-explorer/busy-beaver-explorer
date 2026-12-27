from chain import mk,nxt3
from lists import rl
import itertools,sys
U = len(sys.argv) > 1 and sys.argv[1] == 'U'   # form without the trailing x
bad=0;n=0;single=set()
for a in range(8,48,6):
  for c in range(8,40,2):
    for d in range(8,40):
        r,out=nxt3((3,mk([a,'x','|',c,'x','|',d]+([] if U else ['x']))))
        n+=1
        if U:
            if d%2==0: exp='3 %d x | %d x | %d x'%(a//2-1,(a+c)//2,d+c//2+3)
            elif d%4==3: exp='3 %d x | %d x | %d'%(a//2-1,a//2+c+3*(d-3)//4+7,(d-3)//4)
            else: exp=None
        elif d%2==0: exp='3 %d x | %d x | %d x'%(a//2-1,(a+c)//2,d+c//2+4)
        elif d%4==1: exp='3 %d x | %d x | %d'%(a//2-1,a//2+c+3*(d-1)//4+6,(d-1)//4)
        else: exp=None
        got=out[-1] if out else r
        if exp is None:
            single.add((r, int(got.split()[1])-(a+c+d) if r=='single' else got))
        elif got!=exp or r=='single': bad+=1; print('BAD',a,c,d,got,'exp',exp)
print('form','U' if U else 'T',n,'cases',bad,'bad; ending class (kind, ones of the single list minus a+c+d):',single)
