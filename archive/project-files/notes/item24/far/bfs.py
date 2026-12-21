import sys,collections
from itertools import product
TM="1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB"
def parse(s):
    t={}
    for i,g in enumerate(s.split('_')):
        for r in (0,1):
            x=g[3*r:3*r+3]
            t[(i,r)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
    return t
tm=parse(TM)
L=open(sys.argv[1]).read().split('\n'); n=int(L[0].split()[2]); T=[tuple(map(int,L[1+i].split())) for i in range(n)]
pred=collections.defaultdict(list)
for r in range(n):
    for b in (0,1): pred[(T[r][b],b)].append(r)
rep={0:''}; q=collections.deque([0])
while q:
    s=q.popleft()
    for b in (0,1):
        t=T[s][b]
        if t not in rep: rep[t]=str(b)+rep[s]; q.append(t)
MAXL=int(sys.argv[2])
# config: (state, left string (tape order, nearest head at end), r) ; r = DFA state of right part INCLUDING head cell
start=(0,'',0)
par={start:None}; dq=collections.deque([start])
while dq:
    c=dq.popleft(); s,left,r=c
    # head cell: any b with pred: r = delta(r',b)
    for b in (0,1):
        for r1 in pred.get((r,b),[]):
            tr=tm[(s,b)]
            if tr is None:
                # halt: print path
                path=[]; x=c
                while x: path.append(x); x=par[x]
                for (ss,ll,rr) in reversed(path): print('ABCDEF'[ss], ll[-50:], '|', rep[rr][:50])
                print('HALT reading',b,'right rest',rep[r1]); sys.exit()
            w,d,ns=tr
            if d==1:
                nl=left+str(w)
                if len(nl)>MAXL: continue
                nc=(ns,nl,r1)
            else:
                # move left: pop left (blank if empty), push w onto right
                if left: c2=left[-1]; nl=left[:-1]
                else: c2='0'; nl=''
                r2=T[r1][w]; r3=T[r2][int(c2)]
                nc=(ns,nl,r3)
            if nc not in par: par[nc]=c; dq.append(nc)
print('no halt within bound, states',len(par))
