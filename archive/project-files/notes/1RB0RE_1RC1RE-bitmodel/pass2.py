import sys,collections,random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/py')
import bitmodel as bm
T=bm.table()
def trace(cells,q):
    """rightward pass: for each boundary b (between cell b and b+1) the last time it is crossed rightward before the head first passes the right end."""
    tape=dict(enumerate(cells)); p=0; s=q; hi=len(cells)-1; last={}
    for n in range(1000000):
        tr=T[(s,tape.get(p,0))]
        if tr is None: return None
        tape[p]=tr[0]; 
        if tr[1]==1: last[p]=(n,tr[2],[tape.get(i,0) for i in range(0,p+1)],[tape.get(i,0) for i in range(p+1,hi+1)])
        p+=tr[1]; s=tr[2]
        if p>hi: return last,(s,[tape.get(i,0) for i in range(0,hi+1)])
random.seed(3); K=int(sys.argv[1])
rules=collections.defaultdict(set); ends=collections.defaultdict(set); untouched=True
for trial in range(2000):
    w=[0]+[random.randrange(2) for _ in range(random.randrange(6,30))]
    cells=bm.cells_of(w); r=trace(cells,3)
    if r is None: continue
    last,(es,et)=r
    for j in range(0,len(w)-1):
        b=2*j+1; n,s,left,right=last[b]; n2,s2,left2,right2=last[b+2]
        if right!=cells[b+1:]: untouched=False
        assert n2>n
        rules[('ABCDEF'[s],tuple(left[-K:]),(cells[b+1],cells[b+2]))].add(('ABCDEF'[s2],tuple(left2[-K-2:])))
    b=2*len(w)-1
print('right part untouched at last crossing:',untouched)
amb=0
for k,v in sorted(rules.items(),key=str):
    print(k,'->',sorted(v)); amb+=len(v)>1
print('ambiguous',amb,'rules',len(rules))
