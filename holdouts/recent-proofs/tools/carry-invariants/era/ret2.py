"""Sequence of returns to the event cell: every time the head comes back to cell 0 from the right after having been at
least R cells right of it, record the state. Is the outcome a function of (a, b, that sequence)?"""
import sys, json, glob, collections
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))
from feat import parse_show
from wordchain import tape_left, tape_right
M=sys.argv[1] if len(sys.argv)>1 else '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---'
T={}
for s,row in enumerate(M.split('_')):
    for b in (0,1):
        t=row[3*b:3*b+3]
        if t[2]!='-': T[(s,b)]=(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def returns(n,nw,w,R=6,limit=10**6):
    L=tape_left(n,nw); Rt=tape_right(w); tape={}
    for i,c in enumerate(L): tape[i-len(L)]=int(c)
    for i,c in enumerate(Rt): tape[i]=int(c)
    end=len(Rt); p=0; s=0; far=0; seq=[]; past=False
    for k in range(limit):
        bb=tape.get(p,0)
        if (s,bb) not in T: return seq,'halt'
        x=T[(s,bb)]; tape[p]=x[0]; p+=x[1]; s=x[2]
        if p>=end: past=True
        far=max(far,p)
        if past and p==0 and x[1]<0 and far>=R:
            seq.append(('ABCDEF'[s],far>=end)); far=0
            if len(seq)>6: return seq,'cut'
        if p<-3*nw-2: return seq,'left'
    return seq,'limit'
if __name__=='__main__':
    R=[json.loads(l) for f in glob.glob('tg_*.jsonl') for l in open(f)]
    rows=[]
    for d in R:
        n,nw,ws=parse_show(d['chain']); w=[[(v>>j)&1 for j in range(k)] for v,k in ws]
        seq,end=returns(n,nw,w)
        rows.append((d['a'],d['b'],seq,end,d['halt']))
    C=collections.defaultdict(lambda:[0,0])
    for a,b,seq,end,h in rows: C[(a,b,tuple(map(tuple,seq[:3])))][h]+=1
    print('conflicts',sum(min(v) for v in C.values()),'keys',len(C))
    D=collections.defaultdict(lambda:[0,0])
    for a,b,seq,end,h in rows: D[tuple(map(tuple,seq[:3]))][h]+=1
    for k in sorted(D,key=lambda k:-sum(D[k]))[:25]: print(k,D[k])
