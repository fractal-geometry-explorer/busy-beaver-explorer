import sys,collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/py')
import bitmodel as bm, random
T=bm.table()
def trace(cells,q):
    tape=dict(enumerate(cells)); p=0; s=q; hi=len(cells)-1; mx=0; recs=[]
    for n in range(100000):
        tr=T[(s,tape.get(p,0))]
        if tr is None: return recs
        tape[p]=tr[0]; p+=tr[1]; s=tr[2]
        if p>hi: return recs
        if p>mx:
            mx=p; recs.append(('R',p,s,[tape.get(i,0) for i in range(0,hi+1)],0))
    return recs
random.seed(3)
rules=collections.defaultdict(set)
for K in (3,):
  for trial in range(300):
    w=[0]+[random.randrange(2) for _ in range(random.randrange(6,30))]
    if bm.model(w) is None: continue
    cells=bm.cells_of(w); recs=trace(cells,3)
    R=[r for r in recs if r[0]=='R']
    # records when head first reaches odd positions p (boundary between pair j-1.. ) : p even = start of pair
    prev=None
    for r in R:
        _,p,s,tp,lo=r
        if p%2==0 and p<len(cells):
            key=('ABCDEF'[s],tuple(tp[max(0,p-K):p]))
            if prev is not None:
                (ps,pl,pp,pb)=prev
                rules[(ps,pl,pb)].add((key[0],key[1]))
            prev=(key[0],key[1],p,(cells[p],cells[p+1], cells[p+2] if p+2<len(cells) else None))
for k,v in sorted(rules.items(),key=str): print(k,'->',sorted(v))
