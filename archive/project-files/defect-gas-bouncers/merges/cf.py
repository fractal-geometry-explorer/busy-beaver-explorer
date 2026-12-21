# Counterfactual at each interior merge: real tape around the pair, head on the arrival cell in each state that moves
# the same way on that symbol; does the run halt before the head leaves the window?
import sys
sys.path.insert(0,'..')
from tm import parse
M,f,dirc=sys.argv[1],sys.argv[2],sys.argv[3]; T=parse(M); dr=-1 if dirc=='L' else 1
def run(t,p,st,maxn=2000000):
    # follow the 000 block (1 000 1) left near the pair: report HALT, 'no 000', 'destroyed', or the state of the next
    # head that reaches it from the far side (moving the slow way), or 'out' if the head leaves the window first
    t=list(t); n=0; p0=p; blk=None; away=False
    def is000(c): return t[c-1]==1 and t[c]==0 and t[c+1]==0 and t[c+2]==0 and t[c+3]==1
    while 0<p<len(t)-1 and n<maxn:
        tr=T[(st,t[p])]
        if tr is None: return 'HALT'
        w,d,ns=tr; t[p]=w; p+=d; st=ns; n+=1
        if blk is None and abs(p-p0)>=10:
            cs=[c for c in range(p0-10,p0+10) if is000(c)]
            if not cs: return 'no 000'
            blk=cs[0]
        if blk is not None:
            if not is000(blk): return 'destroyed'
            if (dr<0 and d==-1 and p==blk+3) or (dr>0 and d==1 and p==blk-1):
                a='arrive '+'ABCDEF'[st]
                for k in range(60):
                    tr=T[(st,t[p])]
                    if tr is None: return a+', halts'
                    w,d,ns=tr; t[p]=w; p+=d; st=ns
                return a
    return 'out' if n<maxn else 'loop'
def cycle():
    pairs=set()
    for st0 in range(6):
      for off in range(2):
        t=[(i+off)%2 for i in range(200)]; p=100; st=st0; seen=[]; ok=True
        for k in range(40):
            tr=T[(st,t[p])]
            if tr is None or tr[1]!=dr: ok=False;break
            seen.append((st,t[p])); w,d,ns=tr; t[p]=w; p+=d; st=ns
        if ok: pairs|=set(seen[20:])
    return pairs
CY=cycle(); print('travel cycle',sorted(('ABCDEF'[a],b) for a,b in CY))
from collections import Counter
C=Counter(); rows=[]
for ln in open(f):
    a=ln.split()
    if len(a)<4: continue
    n,s,x,w=int(a[0]),a[1],int(a[2]),a[3]; W=len(w)//2
    t=[int(c) for c in w]
    # interior only: the 20 cells beyond the pair on the slow side are not blank
    side = w[W-4-20:W-4] if dr<0 else w[W+5:W+25]
    if set(side)=={'0'}: continue
    r=t[W]; res={}
    for st in range(6):
        tr=T[(st,r)]
        if (st,r) not in CY: continue
        res['ABCDEF'[st]]=run(t,W,st)
    far = w[W+1:W+81] if dr<0 else w[W-80:W][::-1]
    walls=[i for i in range(len(far)-1) if far[i]==far[i+1]]
    rows.append((n,s,res,walls))
    C[(s,tuple(sorted(res.items())))]+=1
for r in rows: print(*r)
print(C)
