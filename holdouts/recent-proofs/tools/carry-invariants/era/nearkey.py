"""For each targeted sample: the cells right of the event cell at the moment the wave first comes back to it.
Then: is the outcome a function of (a, b, the first K of those cells)?"""
import sys, json, glob, collections
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))
from feat import parse_show
from wordchain import tape_left, tape_right
M='1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---'
T={}
for s,row in enumerate(M.split('_')):
    for b in (0,1):
        t=row[3*b:3*b+3]
        if t[2]!='-': T[(s,b)]=(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def near(n,nw,w,K=64):
    L=tape_left(n,nw); R=tape_right(w); tape={}
    for i,c in enumerate(L): tape[i-len(L)]=int(c)
    for i,c in enumerate(R): tape[i]=int(c)
    end=len(R); p=0; s=0; past=False
    for k in range(10**6):
        bb=tape.get(p,0)
        if (s,bb) not in T: return None
        x=T[(s,bb)]; tape[p]=x[0]; p+=x[1]; s=x[2]
        if p>=end: past=True
        if past and p==0: return 'ABCDEF'[s]+''.join(str(tape.get(i,0)) for i in range(1,K+1))
    return None
if __name__=='__main__':
    R=[json.loads(l) for f in glob.glob('tg_*.jsonl') for l in open(f)]
    R=[d for d in R if d['ev']=='A']
    rows=[]
    for d in R:
        n,nw,ws=parse_show(d['chain']); w=[[(v>>j)&1 for j in range(k)] for v,k in ws]
        rows.append((d['a'],d['b'],near(n,nw,w),d['halt']))
    json.dump(rows,open('near.json','w'))
    for K in (4,8,12,16,24,32,48,64):
        C=collections.defaultdict(lambda:[0,0])
        for a,b,t,h in rows: C[(a,b,t[:K+1] if t else None)][h]+=1
        print(K,'conflict samples',sum(min(v) for v in C.values()),'keys',len(C))
