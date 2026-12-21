from sim import T
# local cells: index 0 = a-4 ... after prologue state. Start from the LongP2 config itself: C at a reading 0.
# local window cells a-4 .. a+3 (a+3 = 0 by Good); left of a-4 = oracle U.  cells right of a+3: unknown -> treat reaching as 'OUT'
BASE=-4
def explore(start_tape, maxcalls=8):
    res=[]
    def go(tape,p,s,hist,t):
        while True:
            if t>0 and p==0:
                res.append((hist,'RET'+s)); return
            if p<BASE:
                if len(hist)>=maxcalls: res.append((hist,'DEPTH')); return
                for r in 'ABCDEF':
                    go(dict(tape),BASE,r,hist+[(s,r)],t+1)
                return
            if p>3: res.append((hist,'OUTRIGHT')); return
            tr=T[(s,tape[p])]
            if tr is None: res.append((hist,'HALT')); return
            tape[p]=tr[0]; p+=tr[1]; s=tr[2]; t+=1
    go(dict(start_tape),0,'C',[],0)
    return res
# a-4..a-1 = 1 1 0 1 (a-4=1,a-3=1,a-2=0,a-1=1); a=0, a+1=a+2=1, a+3=0
start={-4:1,-3:1,-2:0,-1:1,0:0,1:1,2:1,3:0}
res=explore(start,6)
from collections import Counter
print(Counter(r for h,r in res))
for h,r in res:
    if r!='RETC' and r!='DEPTH': print(h,r)
print('---good ones (short):')
for h,r in res:
    if r=='RETC' and len(h)<=6: print(h)
