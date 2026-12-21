import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/py')
import stackmap as S
from trace import rle
def run(s, k=3):
    w=S.build(s); pad=100
    tape=[0]*pad+[int(c) for c in w]+[0]*400
    h,q,st=pad+len(w),'C',0
    while st<10**6:
        if q=='C' and all(tape[h+i]==0 for i in range(k)):
            end = not any(tape[h:])
            left=S.parse_stack(tape,h)
            rest=''.join(map(str,tape[h:])).rstrip('0')
            print(st,'END' if end else 'wall', left, 'R=',rest[:80])
            if end and st>0: return
        t=S.T[(q,tape[h])]
        if t is None: print('HALT'); return
        tape[h]=t[0]; h+=t[1]; q=t[2]; st+=1
run(eval(sys.argv[1]), int(sys.argv[2]) if len(sys.argv)>2 else 3)
