from ret import T, D
import random
from collections import Counter
def cross(r):
    tape=list(map(int,'0100'+r))+[0]*400; pos=0; q=0; cr=Counter()
    while pos>=0:
        b=tape[pos]; t=T[(q,b)]
        if t is None: return None
        tape[pos]=t[0]; np=pos+t[1]
        cr[max(pos,np)]+=1   # boundary between cells max-1 and max
        pos=np; q=t[2]
    return max(cr.values()), cr
random.seed(3); H=Counter()
for _ in range(20000):
    ts=[random.choice(['D','D','10']) for _ in range(random.randint(0,10))]
    r=''.join(D(random.randint(0,9)) if t=='D' else t for t in ts)
    res=cross(r)
    H['halt' if res is None else res[0]]+=1
print(sorted(H.items(), key=lambda x:str(x)))
