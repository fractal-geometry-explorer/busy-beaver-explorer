from sim import T
import sys
BASE=int(sys.argv[1]) if len(sys.argv)>1 else -4
ALLOW={'D':'B','C':'BE','A':'ABCEF','B':'ABCEF','E':'ABCEF','F':'ABCEF'}
def explore(start, maxcalls=12):
    res=[]
    def go(tape,p,s,hist,t):
        while True:
            if t>0 and p==0: res.append((hist,'RET'+s)); return
            if p<BASE:
                if len(hist)>=maxcalls: res.append((hist,'DEPTH')); return
                for r in ALLOW[s]: go(dict(tape),BASE,r,hist+[(s,r)],t+1)
                return
            if p>3: res.append((hist,'OUTRIGHT')); return
            tr=T[(s,tape[p])]
            if tr is None: res.append((hist,'HALT')); return
            tape[p]=tr[0]; p+=tr[1]; s=tr[2]; t+=1
    go(dict(start),0,'C',[],0); return res
start={-4:1,-3:1,-2:0,-1:1,0:0,1:1,2:1,3:0}
for q in range(BASE,-4): start[q]=0
from collections import Counter
res=explore(start)
print(Counter(r for h,r in res))
for h,r in res: print(h,r)
