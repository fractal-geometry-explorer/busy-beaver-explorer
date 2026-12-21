import sys; sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
from vx import VX, M1, Halt
from ws import *
T={'o':'0110','i':'0010','D':'1100'}
Rr={'0110':'o','0010':'i','1100':'D'}
def parse(out):
    toks=[]; k=0
    while k<len(out):
        q=out[k:k+4].ljust(4,'0')
        if q in Rr: toks.append(Rr[q]); k+=4
        else: return None
    return toks
def cep(cells):
    y=VX(M1); y.t=list(cells); y.V(0,2047)
    first=y.t[0]; y.t=y.t[1:]; y.V(0,253954)
    t=y.t
    while t and t[-1]==0: t=t[:-1]
    return first,t
w=Pre+list('o'*10)+list(sys.argv[1])
c=[int(ch) for ch in ''.join(T[t] for t in w)]
for e in range(int(sys.argv[2])):
    try: first,c=cep(c)
    except Halt as h: print('epoch',e+1,'HALT',h); break
    p=parse(''.join(map(str,c)))
    print('epoch',e+1,'first cell',first,'pure' if p else 'impure', len(c), ''.join(map(str,c))[-60:])
