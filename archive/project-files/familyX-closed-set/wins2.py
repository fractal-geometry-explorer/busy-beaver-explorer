import sys
sys.path.insert(0,'.')
from vx import *
K=int(sys.argv[1]); R=int(sys.argv[2])
x=VX(M1); x.start()
seen={}
class P(dict):
    def __setitem__(self,i,v):
        w=''.join(str(x.g(i+k)) for k in range(K))
        if w not in seen: seen[w]=x.round_no
    def get(self,i,d=0): return 0
x.prof=P()
hist=[]
while x.round_no<R:
    x.round()
    if x.round_no%8==0: hist.append((x.round_no,len(seen)))
print(hist)
if len(sys.argv)>3:
    for w in sorted(seen): print(w, seen[w])
