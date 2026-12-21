import sys
sys.setrecursionlimit(1000000)
import tokz
from tokz import T,stats
R=int(sys.argv[1])
T[:]=list('LLLzLLOLOI')
import re
def rl(s): return re.sub(r'(L+|O+|I+)',lambda m:m.group(1)[0]+(str(len(m.group(1))) if len(m.group(1))>1 else ''),s)
prev={}
for k in range(6,R+1):
    stats['die']=[]
    before=''.join(T)
    tokz.An(1,0); T.insert(0,'x'); tokz.norm()
    while T and T[-1]=='O': T.pop()
    s=''.join(T)
    if k>=R-7:
        d=[x for x in stats['die'] if x[0]=='IO']
        p=d[0][2] if d else -1
        m=(k+1)//2
        # common prefix with two rounds ago
        q=prev.get(k-2,'')
        # strip leading L-run + marker + L-run
        def body(u):
            mm=re.match(r'^L+(z|xO)L+',u); return u[mm.end():], mm.end()
        b,off=body(s); c=0
        if q:
            b2,_=body(q)
            while c<min(len(b),len(b2)) and b[c]==b2[c]: c+=1
        print(k,'len',len(s),'die',p,'bodyoff',off,'stable',c,'| before-die ctx:',before[p-12:p+8] if p>0 else '', '| after:',s[p-12:p+8])
    prev[k]=s
