import sys, random
sys.path.insert(0,'.')
import vxrec as vx
from wparse import wparse
TOK={'D':'1100','o':'0110','i':'0010'}
def op(body,N1=2047,N2=253952):
    x=vx.VX(vx.M1); x.t=[int(c) for c in body]
    x.V(0,N1)
    x.t=[1,1,0]+x.t; x.V(0,1)
    assert x.t[:4]==[1,1,0,0], ''.join(map(str,x.t[:10]))
    x.t=x.t[4:]
    x.V(0,N2)
    while x.t and x.t[-1]==0: x.t.pop()
    return x.word()
def nw(w):
    p=wparse(w); return None if p is None else sum(1 for c in p if c[0] in '[<')
if __name__=='__main__':
  for toks in sys.argv[2:]:
      b=''.join(TOK[c] for c in eval(toks)); hist=[]
      try:
          for e in range(int(sys.argv[1])):
              b=op(b); hist.append(nw(b))
          print(toks,'widgets per epoch',hist, 'len',len(b))
      except vx.Halt as ex: print(toks,'HALT at epoch',len(hist),hist,str(ex))
      except AssertionError as ex: print(toks,'U-assert at epoch',len(hist),ex)
