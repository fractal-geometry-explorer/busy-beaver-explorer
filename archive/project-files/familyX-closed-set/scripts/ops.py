import sys, random
sys.path.insert(0,'.')
import vxn as vx
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
TOK={'D':'1100','o':'0110','i':'0010'}
def ops(toks):
    body=''.join(TOK[c] for c in toks)
    x=vx.VX(vx.M1); x.t=[int(c) for c in '00110'*3+F+body]; x.round_no=0
    b=[15+90]; ev=[]
    def rec(self,i,k=0,n=1):
        if k==0 and b[0]<=i<b[0]+4:
            ev.append((x.round_no,i-b[0],n,''.join(map(str,self.t[i:i+7]))))
    vx.REC=rec
    for r in range(4): x.round(); b[0]+=1
    return ev
if __name__=='__main__':
    for toks in sys.argv[1:]:
        ev=ops(toks if toks!='-' else '')
        print(repr(toks), len(ev), [ (r,o,n,w) for r,o,n,w in ev])
