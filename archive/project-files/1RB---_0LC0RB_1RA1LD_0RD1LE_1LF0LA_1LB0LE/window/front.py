import sys,re
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
from vx import *
x=VX(M1); x.start()
R=int(sys.argv[1])
def toks(w):
    out=[];i=0;pos=[]
    while i<len(w):
        s=w[i:i+7]
        for t,c in (('1100','D'),('0010','b'),('0110','a')):
            if s.startswith(t): out.append(c);pos.append(i);i+=4;break
        else: out.append(w[i]);pos.append(i);i+=1
    return out,pos
for r in range(5,R+1):
    x.round()
    w=x.word()
    # strip leading 00110s
    e=0
    while w.startswith('00110'): w=w[5:]; e+=1
    t,p=toks(w)
    # find last non-abD token
    last=max([j for j,c in enumerate(t) if c not in 'abD'],default=-1)
    print(r, e, ''.join(t[:last+1]), '| len', len(t)-last-1, 'rest from bit', p[last+1] if last+1<len(p) else None)
