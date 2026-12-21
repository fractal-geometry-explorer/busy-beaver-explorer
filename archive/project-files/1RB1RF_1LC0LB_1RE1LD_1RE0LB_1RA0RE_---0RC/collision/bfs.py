"""BFS over (counter, tail) for the normal shape: E-visits and A-carries, exact sends, tail of at most LMAX words
before the row (longer ones are dropped and counted). Counter must stay a standard 3-word phase or the state is
reported as 'leaves the shape'."""
import sys
sys.path.insert(0,'/tmp/col')
from scaled import T
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
PH={x:i for i,x in enumerate(CYC[3][0])}
LMAX=int(sys.argv[1]); NR=LMAX+6
def send(X, st):
    pre=('0110' if st=='E' else '1101')*3
    s=pre+X+'1001'*NR+'1'
    t=[int(c) for c in s]+[0]*80; h=0 if st=='E' else 12; n=0
    while h>=0:
        o=T[st][t[h]]
        if o is None: return 'HALT'
        t[h],d,st=o; h+=d; n+=1
        if n>10**5: return 'LONG'
    if st not in 'BD': return 'RET'+st
    Y=''.join(map(str,t)).rstrip('0')
    if not Y.startswith('0110'*3): return 'ZERO'   # touched the zero words / marks wrongly
    Y=Y[12:]
    # strip the row and end: Y should end with '1001'*k+'1'
    assert Y.endswith('1'); Y=Y[:-1]
    while Y.endswith('1001'): Y=Y[:-4]
    return Y
from collections import deque, Counter
start=[x for x in PH]
seen=set(start); q=deque(start); bad=Counter(); badex={}; over=0
while q:
    X=q.popleft()
    for st in 'EA':
        Y=send(X,st)
        if Y in ('HALT','LONG','ZERO') or Y.startswith('RET'):
            bad[Y]+=1; badex.setdefault(Y,(X,st)); continue
        if Y[:12] not in PH:
            bad['leaves']+=1; badex.setdefault('leaves',(X,st,Y[:12])); continue
        if len(Y)//4-3>LMAX: over+=1; continue
        if Y not in seen: seen.add(Y); q.append(Y)
print('states',len(seen),'over',over,'bad',dict(bad))
for k,v in badex.items(): print(k, v)
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
ctx=Counter()
for X in seen:
    ws=[DEC.get(X[k:k+4],'?'+X[k:k+4]) for k in range(12,len(X),4)]
    for i,w in enumerate(ws):
        if '*' in w or '?' in w: ctx[(ws[i-1] if i else '^')+' '+w]+=1
print(sorted(ctx.items()))
