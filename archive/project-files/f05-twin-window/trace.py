import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py'); sys.path.insert(0,'/tmp/tw')
import frames, gen_twins as g
from tree import table
x,y=g.PAIRS[int(sys.argv[1])]
s=sys.argv[2]; i0=s.index('[')
cells=s.replace('[','').replace(']','')
for M in (x,y):
    t=table(frames.info(M)[1]); tape={i-i0:int(c) for i,c in enumerate(cells)}
    pos,st=0,'D'
    for k in range(int(sys.argv[3])):
        lo,hi=-i0,len(cells)-i0
        print(st, ''.join(('[%d]'%tape.get(p,0)) if p==pos else str(tape.get(p,0)) for p in range(lo,hi)))
        if pos not in tape: break
        a=t[(st,tape[pos])]
        if a is None: print('HALT');break
        w,d,st=a; tape[pos]=w; pos+=1 if d=='R' else -1
    print()
