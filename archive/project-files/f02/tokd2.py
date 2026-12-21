import sys,re
sys.setrecursionlimit(1000000)
import tokz
from tokz import T,stats
R=int(sys.argv[1])
T[:]=list('LLLzLLOLOI')
prev={}
def bal(s,p): return s[:p].count('L')-s[:p].count('O')-s[:p].count('I')
for k in range(6,R+1):
    stats['die']=[]
    before=''.join(T)
    tokz.An(1,0); T.insert(0,'x'); tokz.norm()
    while T and T[-1]=='O': T.pop()
    s=''.join(T)
    if k>=R-11:
        d=[x for x in stats['die'] if x[0]=='IO']; p=d[0][2]
        q=prev.get(k-2,''); c=0
        while c<min(len(s),len(q)+1) and (s[c+1]==q[c] if c<len(q) and c+1<len(s) else False): c+=1
        # min position where balance of 'before' hits <=0
        b=0; z=None
        for i,t in enumerate(before):
            b+= 1 if t=='L' else (-1 if t in 'OI' else 0)
            if b<=0 and i>10: z=i; break
        print(k,'len',len(s),'die',p,'bal_before_at_die',bal(before,p),'first zero-balance pos',z,'stable~',c, 'bal at end',bal(before,len(before)))
    prev[k]=s
