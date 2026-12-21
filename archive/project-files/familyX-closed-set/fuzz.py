import sys, random
sys.path.insert(0,'.')
from vx import *
random.seed(int(sys.argv[1])); R0=int(sys.argv[2]); T=int(sys.argv[3]); NR=int(sys.argv[4])
x=VX(M1); x.start()
while x.round_no<R0: x.round()
base=list(x.t)
# aligned digit positions: scan parse of tokens
res={'halt':0,'ok':0}; ex=[]
for t in range(T):
    y=VX(M1); y.t=list(base); y.round_no=R0
    # pick random occurrence of 0110 or 0010 and flip
    s=''.join(map(str,base)); occ=[i for i in range(len(s)-4) if s[i:i+4] in ('0110','0010')]
    occ=[j for j in occ if j>int(sys.argv[5])] ; i=random.choice(occ); y.t[i+1]^=1
    try:
        for k in range(NR): y.round()
        res['ok']+=1
    except Halt as h:
        res['halt']+=1; ex.append((i,len(s),y.round_no,str(h)[:40]))
print(res, ex[:5])
