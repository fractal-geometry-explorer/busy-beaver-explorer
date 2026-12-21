import sys, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
from collections import Counter
S='ABCDEF'
def blocks(c):
    s=''.join(map(str,c)).rstrip('0'); return [len(p) for p in s.split('0')]
C=Counter(); ex={}
for L in range(0,7):
    for tl in itertools.product(range(0,8),repeat=L):
        cells=[0,1]*4+[1,1]+tail_cells(list(tl))+[0]*60
        pos=8; st=1
        for n in range(100000):
            a=cells[pos]
            if st==5 and a==1: break
            tr=T[(st,a)]; cells[pos]=tr[0]; pos+=tr[1]; st=tr[2]
            if pos<8:
                if S[st]=='B':
                    b=tuple(blocks(cells[8:])[:4]); C[b]+=1; ex.setdefault(b,tl)
                break
for k,v in sorted(C.items()): print(v,k,ex[k])
