import sys
from sim import *
li=int(sys.argv[1]); a=int(sys.argv[2]); b=int(sys.argv[3]); times=[int(x) for x in sys.argv[4].split(',')]
tape,p,s,lo,hi=load(li)
t=0; ov=None; ti=0
while ti<len(times):
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT',t); break
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    p+=tr[1]; s=tr[2]; t+=1
    if ov is None and p<lo: ov=t; print('overflow at',t)
    if ov is not None and t-ov==times[ti]:
        print(f'{t-ov:8d} {p:6d} {s} {s_of(tape,a,b)}'); ti+=1
