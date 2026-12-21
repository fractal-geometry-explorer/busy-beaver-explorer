import sys, random
sys.path.insert(0,'.')
import vxrec as vx
from wparse import wparse
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
TOK={'D':'1100','o':'0110','i':'0010'}
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); Lmax=int(sys.argv[3]); E=int(sys.argv[4])
res={'ok':0,'halt':0,'bad_end':0,'impure':0,'deep':0}; ex=[]
for t in range(N):
    L=random.randint(0,Lmax); pD=random.random()
    toks=''.join(random.choices('Doi',[pD,(1-pD)/2,(1-pD)/2])[0] for _ in range(L))
    body=''.join(TOK[c] for c in toks)
    x=vx.VX(vx.M1); x.t=[int(c) for c in '00110'*3+F+body]; x.round_no=0
    try:
        for e in range(E):
            for r in range(4): x.round()
            w=x.word(); m=0
            while w.startswith('00110',5*m): m+=1
            X=w[5*m:]
            if not X.startswith(F): res['bad_end']+=1; ex.append(('end',toks,X[:100])); break
            p=wparse(X[90:])
            if p is None or any(c.startswith('[') or c.startswith('<') for c in p): res['impure']+=1; ex.append(('impure',toks,''.join(p or [])[:80])); break
        else: res['ok']+=1
    except vx.Halt as e: res['halt']+=1; ex.append(('halt',toks,str(e)))
    except RecursionError: res['deep']+=1
print(res)
for e in ex[:8]: print(e)
