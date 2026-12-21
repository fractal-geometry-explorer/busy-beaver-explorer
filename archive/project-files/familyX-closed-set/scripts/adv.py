import sys
sys.path.insert(0,'.')
import vxrec as vx
from wparse import wparse
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
TOK={'D':'1100','o':'0110','i':'0010'}
def epoch(toks,E=1):
    body=''.join(TOK[c] for c in toks)
    x=vx.VX(vx.M1); x.t=[int(c) for c in '00110'*3+F+body]; x.round_no=0
    try:
        for e in range(E):
            for r in range(4): x.round()
            w=x.word(); m=0
            while w.startswith('00110',5*m): m+=1
            X=w[5*m:]
            if not X.startswith(F): return 'front changed'
            p=wparse(X[90:])
            if p is None or any(c[0] in '[<' for c in p): return 'impure '+''.join(p or [])[-60:]
        return 'ok'
    except vx.Halt as e: return 'HALT '+str(e)
for t in sys.argv[1:]:
    toks=eval(t)
    print(t, epoch(toks))
