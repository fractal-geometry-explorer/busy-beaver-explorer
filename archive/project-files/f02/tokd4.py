import sys,re
sys.setrecursionlimit(1000000)
import tokz
from tokz import T,stats
R=int(sys.argv[1]); step=int(sys.argv[2])
T[:]=list('LLLzLLOLOI')
# instrument: remaining visits at death
orig=tokz.Eh
cur={'n':None}
for k in range(6,R+1):
    stats['die']=[]
    before=''.join(T)
    tokz.An(1,0); T.insert(0,'x'); tokz.norm()
    while T and T[-1]=='O': T.pop()
    if k%step==0:
        d=[x for x in stats['die'] if x[0]=='IO']; p=d[0][2] if d else -1
        z=len(before)-len(re.search(r'[OI]*$',before).group(0))
        n=len(re.search(r'(IOOO)*I$',before).group(0))//4
        bal=lambda q: before[:q].count('L')-before[:q].count('O')-before[:q].count('I')
        print(k,'len',len(before),'Zstart',z,'|Z|',len(before)-z,'die',p,'die-Z',p-z,'periods',n,'bal(Z)',bal(z),'bal(die)',bal(p),'minbal after body start',min(bal(q) for q in range(k+2,len(before))),flush=True)
