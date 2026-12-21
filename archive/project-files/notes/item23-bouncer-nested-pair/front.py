import sys
from collections import deque, Counter
TM=sys.argv[1]; START=sys.argv[2]; MAXD=int(sys.argv[3])
rules={}
for qi,part in enumerate(TM.split('_')):
    for s in range(2):
        t=part[3*s:3*s+3]
        if t[2]!='-': rules[('ABCDEF'[qi],s)]=(int(t[0]),1 if t[1]=='R' else -1,t[2])
def run(q, r, x, limit=10**6):
    # head at frontier cell (value x), r = list of cells to its right (then blank)
    tape=[x]+list(r); pos=0
    for _ in range(limit):
        s = tape[pos] if pos < len(tape) else 0
        if q=='A' and pos>=len(tape) or (q==START and all(c==0 for c in tape[pos:])) and _>0:
            return ('END',)
        key=(q,s)
        if key not in rules: return ('HALT',)
        w,d,q2=rules[key]
        if pos>=len(tape): tape+= [0]*(pos-len(tape)+1)
        tape[pos]=w; pos+=d; q=q2
        if pos<0:
            # new frontier
            rr=tape
            while rr and rr[-1]==0: rr=rr[:-1]
            return ('F',q,tuple(rr))
    return ('LONG',)
seen={}
fr=deque()
s0=(START,())
# initial: head at right end in START reading 0 (blank). frontier is the cell left of the head
# simulate from head on 0 with empty right: treat as frontier event with x=0 at position 0? no: the first cell is blank, known 0.
# So run from config head at pos0 of tape [0]; moving left beyond -> frontier.
def run0():
    tape=[0];pos=0;q=START
    while True:
        s=tape[pos] if pos<len(tape) else 0
        if pos>=len(tape): tape+=[0]
        w,d,q2=rules[(q,s)]; tape[pos]=w; pos+=d; q=q2
        if pos<0:
            rr=tape
            while rr and rr[-1]==0: rr=rr[:-1]
            return ('F',q,tuple(rr))
        if pos>=len(tape) and q==START: return ('END',)
first=run0(); print('first',first)
level={(first[1],first[2])}
for d in range(1,MAXD+1):
    nxt=set(); cnt=Counter()
    for (q,r) in level:
        for x in (0,1):
            res=run(q,r,x)
            cnt[res[0]]+=1
            if res[0]=='F': nxt.add((res[1],res[2]))
            elif res[0]=='HALT': print('HALT at depth',d,q,r,x)
    print(d,len(nxt),dict(cnt),max((len(r) for q,r in nxt),default=0),flush=True)
    level=nxt
import pickle; pickle.dump(level,open('level.pkl','wb'))
