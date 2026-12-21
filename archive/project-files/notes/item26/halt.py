import sys,collections
sys.path.insert(0,'/mnt/project-files/notes/item26')
from call import T
W=sys.argv[1]
tape=collections.defaultdict(int); p=0; st=4; tape[1]=1; tape[2]=0
for i,c in enumerate(W): tape[3+i]=int(c)
hist=collections.deque(maxlen=int(sys.argv[2]))
t=0
while True:
    lo=min(tape); hi=max(tape)
    r=T.get((st,tape[p]))
    if r is None: break
    hist.append((t,'ABCDEF'[st],p,''.join(str(tape[k]) for k in range(lo,hi+1)),lo))
    tape[p]=r[0]; p+=r[1]; st=r[2]; t+=1
for (t,s,p,tp,lo) in hist: print(t, s, tp[:p-lo]+'['+tp[p-lo]+']'+tp[p-lo+1:])
print('HALT at',t,'state','ABCDEF'[st])
