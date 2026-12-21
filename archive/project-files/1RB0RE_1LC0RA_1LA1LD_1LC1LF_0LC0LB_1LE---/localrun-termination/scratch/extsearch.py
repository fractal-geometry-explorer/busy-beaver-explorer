import subprocess, itertools, sys
P=subprocess.Popen(['./lr'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def ev(tl):
    P.stdin.write(f"{len(tl)} {' '.join(map(str,tl))}\n"); P.stdin.flush()
    return tuple(map(int,P.stdout.readline().split()))
from collections import Counter
C=Counter(); best={}
n=int(sys.argv[1])
for lp in range(1,n+1):
  for p in itertools.product((1,2),repeat=lp):
    for mid in ([0],[3],[4],[5],[0,0],[6],[7],[0,4]):
      for ly in range(0,n+1-lp):
        for y in itertools.product((1,2),repeat=ly):
          tl=list(p)+mid+list(y)
          o,steps,r,e=ev(tl)
          C[(o,r,e)]+=1
          if (o,r,e) not in best: best[(o,r,e)]=tl
for k in sorted(C): print(k,C[k],best[k])
