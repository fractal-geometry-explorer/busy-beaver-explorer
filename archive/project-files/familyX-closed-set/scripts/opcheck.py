import sys, random
sys.path.insert(0,'.')
import vxrec as vx
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
TOK={'D':'1100','o':'0110','i':'0010'}
def sim(body):
    x=vx.VX(vx.M1); x.t=[int(c) for c in '00110'*3+F+body]; x.round_no=0
    for r in range(4): x.round()
    w=x.word(); m=0
    while w.startswith('00110',5*m): m+=1
    X=w[5*m:]; assert X.startswith(F), X[:95]
    return X[90:]
def op(body,N1,N2):
    x=vx.VX(vx.M1); x.t=[int(c) for c in body]
    if N1: x.V(0,N1)
    x.t=[1,1,0]+x.t; x.V(0,1)
    assert x.t[:4]==[1,1,0,0], x.t[:8]
    x.t=x.t[4:]
    if N2: x.V(0,N2)
    while x.t and x.t[-1]==0: x.t.pop()
    return x.word()
random.seed(int(sys.argv[1]))
N1=int(sys.argv[2]); N2=int(sys.argv[3]); bad=0
for t in range(int(sys.argv[4])):
    toks=''.join(random.choice('Doi') for _ in range(random.randint(0,40)))
    body=''.join(TOK[c] for c in toks)
    a=sim(body).rstrip('0'); b=op(body,N1,N2).rstrip('0')
    if a!=b:
        bad+=1
        if bad<4: print('MISMATCH',toks,'\n sim',a[:80],'\n op ',b[:80])
print('mismatches',bad)
