exec(open('/tmp/gc/ext2.py').read().split("if __name__")[0])
import sys
random.seed(int(sys.argv[1]))
from collections import Counter
C=Counter()
for t in range(int(sys.argv[2])):
    n=random.randint(3,10)
    while True:
        k=random.randint(0,3)
        ws=['m']*k+[random.choice('m012')]+[random.choice('m0123') for _ in range(n-1)]; d0=random.choice('0123')
        if invx(ws,d0): break
    r=oddx(ws,d0)
    C[r[0]]+=1
    if r[0]!='ok' and C[r[0]]<6: print(' '.join(ws),'|',d0,r)
print(C)
