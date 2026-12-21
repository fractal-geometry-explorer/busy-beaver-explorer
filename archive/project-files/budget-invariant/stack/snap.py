import sys
from trace import rle
import stackmap as S
def run(s,maxst,filt):
    w=S.build(s); pad=300
    tape=[0]*pad+[int(c) for c in w]+[0]*(pad*10)
    h,q,st=pad+len(w),'C',0
    prevdir=None
    while st<maxst:
        t=S.T[(q,tape[h])]
        if t is None: print('HALT',st); return
        d=t[1]
        if prevdir is not None and d!=prevdir and filt:
            lo=next(i for i in range(len(tape)) if tape[i]); hi=max(i for i in range(len(tape)) if tape[i])
            print(st, 'turn', rle(tape[lo:max(hi+1,h+1)],h-lo,q)[:300])
        prevdir=d
        tape[h]=t[0]; h+=d; q=t[2]; st+=1
run(eval(sys.argv[1]),int(sys.argv[2]),1)
