import sys; sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
from vx import VX, M1
from ws import *
T={'o':'0110','i':'0010','D':'1100'}
Rr={'0110':'o','0010':'i','1100':'D'}
def cell_epoch(w, n=253952):
    s=''.join(T[t] for t in w)
    y=VX(M1); y.t=[int(ch) for ch in s]; y.V(0,2047); y.t=y.t[1:]; y.V(0,n+2)
    out=''.join(map(str,y.t)).rstrip('0'); toks=[]; k=0
    while k<len(out):
        q=out[k:k+4].ljust(4,'0')
        if q in Rr: toks.append(Rr[q]); k+=4
        else: return None, out
    return toks, out
if __name__=='__main__':
    w=Pre+list('o'*10)+list(sys.argv[1])
    toks,out=cell_epoch(w)
    print('pure' if toks else 'IMPURE', out[-80:])
