from sim import parse
from mlist import mlist
from tok import rle
import sys
M='1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---'
PT={}
def trips(ml, n=1, m=M, maxsteps=10**7, raw=False, tail=''):
    """tape: blank, then L-form built from ml: (01)^m 1 each, preceded by '11' wall as in real run:
    real left-end event: A on blank writes 1 -> B> . We start there: tape '1' + '1'?? we mimic: head A on blank cell left of '1'+body."""
    if m not in PT: PT[m]=parse(m)
    T=PT[m]
    body='1'+''.join('01'*x+'1' for x in ml)+tail
    pad=3*n+60
    tape=[0]*pad+[int(c) for c in body]+[0]*200
    pos=pad-1; s=0; lo=pos; res=[]; steps=0
    while len(res)<n and steps<maxsteps:
        t=T[(s,tape[pos])]
        if t is None: res.append(('HALT',steps)); break
        tape[pos]=t[0]
        if pos<lo and t[1]==1:
            pass
        npos=pos+t[1]
        if npos>=len(tape): tape+= [0]*200
        if pos<=lo and t[1]==1 and steps>0 and pos<lo:
            lo=pos
            st=''.join(map(str,tape[lo:])).rstrip('0')
            res.append((steps, st if raw else rle(mlist(st))))
        pos=npos; s=t[2]; steps+=1
    return res
if __name__=='__main__':
    ml=eval(sys.argv[1]); n=int(sys.argv[2]) if len(sys.argv)>2 else 1
    for r in trips(ml,n): print(*r)
