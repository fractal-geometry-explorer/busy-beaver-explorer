import sys,re
sys.setrecursionlimit(1000000)
import tokz
from tokz import T,stats
R=int(sys.argv[1])
T[:]=list('LLLzLLOLOI')
def rl(s): return re.sub(r'(L+|O+|I+)',lambda m:m.group(1)[0]+(str(len(m.group(1))) if len(m.group(1))>1 else '')+' ',s)
for k in range(6,R+1):
    stats['die']=[]
    before=''.join(T)
    tokz.An(1,0); T.insert(0,'x'); tokz.norm()
    while T and T[-1]=='O': T.pop()
    if k>=R-3:
        p=[x for x in stats['die'] if x[0]=='IO'][0][2]
        print(k,'die',p,'len',len(before)); print(' BEFORE',rl(before[:p]),' || ',rl(before[p:])); print()
