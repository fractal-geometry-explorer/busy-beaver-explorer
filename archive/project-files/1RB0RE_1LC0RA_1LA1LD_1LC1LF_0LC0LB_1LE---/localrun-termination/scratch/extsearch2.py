import subprocess, itertools, sys, random
P=subprocess.Popen(['./lr'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def ev(tl):
    P.stdin.write(f"{len(tl)} {' '.join(map(str,tl))}\n"); P.stdin.flush()
    return tuple(map(int,P.stdout.readline().split()))
from collections import Counter
C=Counter(); best={}
rnd=random.Random(int(sys.argv[1]))
for it in range(int(sys.argv[2])):
    n=rnd.randint(5,120)
    p=[rnd.choice((1,2,2,2)) for _ in range(n)]
    mid=rnd.choice(([0],[3],[4],[5],[6],[7],[0,0],[9],[12]))
    y=[rnd.choice((1,2,1,0,3,4)) for _ in range(rnd.randint(0,8))]
    while y and y[-1]==0: y.pop()
    tl=p+mid+y
    o,steps,r,e=ev(tl)
    k=(o,r if r>0 else 'neg',e)
    C[k]+=1; best.setdefault(k,tl)
for k in sorted(C,key=str): print(k,C[k],best[k] if C[k]<20 else '')
