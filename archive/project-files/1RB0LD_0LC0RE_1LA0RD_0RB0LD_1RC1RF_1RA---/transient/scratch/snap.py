import sys
from sim import *
li=int(sys.argv[1]); B=int(sys.argv[2]); times=[int(x) for x in sys.argv[3].split(',')]; W=int(sys.argv[4]) if len(sys.argv)>4 else 300
tape,p,s,lo,hi=load(li)
t=0; ov=None; ti=0; mx=p
while ti<len(times):
    c=tape.get(p,0); tr=T[(s,c)]
    if tr is None: print('HALT',t); break
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    p+=tr[1]; s=tr[2]; t+=1
    if ov is None and p<lo: ov=t; print('overflow at',t)
    if ov is not None:
        mx=max(mx,p)
        if t-ov==times[ti]:
            print(f'{t-ov:8d} head {p-B:+5d} {s} maxhead {mx-B:+d} | {s_of(tape,B-12,B-1)} {s_of(tape,B,B+2)} {rtok(s_of(tape,B+3,B+W))}')
            ti+=1; mx=p
