import sys, random
sys.path.insert(0,'.')
import vxrec as vx
from wparse import wparse
TOK={'D':'1100','o':'0110','i':'0010'}
def op(body,N1=2047,N2=253952):
    x=vx.VX(vx.M1); x.t=[int(c) for c in body]
    x.V(0,N1)
    x.t=[1,1,0]+x.t; x.V(0,1)
    assert x.t[:4]==[1,1,0,0]
    x.t=x.t[4:]
    while x.t and x.t[-1]==0: x.t.pop()
    mid=x.word()
    x.V(0,N2)
    while x.t and x.t[-1]==0: x.t.pop()
    return mid, x.word()
def pure(w):
    p=wparse(w); return p is not None and not any(c[0] in '[<' for c in p)
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); Lmax=int(sys.argv[3])
stats={'ok':0,'halt':0,'impure':0}; ex=[]
for t in range(N):
    mode=random.random()
    L=random.randint(0,Lmax)
    if mode<0.5:
        pD=random.random(); po=random.random()*(1-pD)
        toks=''.join(random.choices('Doi',[pD,po,1-pD-po])[0] for _ in range(L))
    else:
        # runs
        toks=''
        while len(toks)<L: toks+=random.choice('Doi')*random.randint(1,30)
    try:
        mid,res=op(''.join(TOK[c] for c in toks))
        if pure(res): stats['ok']+=1
        else: stats['impure']+=1; ex.append(('impure',toks,''.join(wparse(res) or ['?'])[:100]))
    except vx.Halt as e: stats['halt']+=1; ex.append(('halt',toks,str(e)))
print(stats)
for e in ex[:6]: print(e)
