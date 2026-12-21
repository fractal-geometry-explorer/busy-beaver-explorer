import sys,re
sys.setrecursionlimit(1000000)
import tokz
from tokz import T,stats
R=int(sys.argv[1]); step=int(sys.argv[2])
T[:]=list('LLLzLLOLOI')
for k in range(6,R+1):
    stats['die']=[]
    before=''.join(T)
    tokz.An(1,0); T.insert(0,'x'); tokz.norm()
    while T and T[-1]=='O': T.pop()
    if k%step<2:
        z=len(before)-len(re.search(r'[OI]*$',before).group(0))
        m=len(re.match(r'L+',before).group(0))
        b=0; mn=10**9; arg=0; prof=[]
        for i,t in enumerate(before):
            if i>=z: break
            b+= 1 if t=='L' else (-1 if t in 'OI' else 0)
            if i>2*m+1 and b<mn: mn=b; arg=i
        print(k,'m',m,'Zstart',z,'bal(Z)',b,'min bal in body before Z',mn,'at',arg, 'min-2m',mn-2*m)
