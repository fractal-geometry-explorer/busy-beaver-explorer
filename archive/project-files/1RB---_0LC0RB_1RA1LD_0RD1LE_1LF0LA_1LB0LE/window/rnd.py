import sys, random; sys.path.insert(0,'.')
from vx import VX,M1,Halt
from fractions import Fraction as F
m={'0110':0,'0010':1,'1100':'D','0000':0}
T={'a':'0110','b':'0010','D':'1100'}
TOK={'0110','0010','1100','0000'}
def pure(s):
    s=s.rstrip('0'); s+='0'*((-len(s))%4)
    return all(s[i:i+4] in TOK for i in range(0,len(s),4))
def val(X):
    X=X.rstrip('0'); X+='0'*((-len(X))%4); w=0; v=F(0)
    for i in range(0,len(X),4):
        t=m[X[i:i+4]]
        if t=='D': w-=1
        else: v+=t*F(2)**w; w+=1
    return v,w
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); pD=float(sys.argv[3])
res={}
for trial in range(N):
    toks=[random.choice('ab')]+[random.choice('ab') if random.random()>pD else 'D' for _ in range(random.randint(5,int(sys.argv[4])))]
    X=''.join(T[t] for t in toks)
    y=VX(M1); y.t=[int(c) for c in X]
    y.t=y.t[1:]; k=0; out='?'
    try:
        while k<5000:
            y.V(0,1); k+=1
            if pure(''.join(map(str,y.t))): out='pure'; break
    except Halt as h: out='HALT'
    except RecursionError: out='rec'
    res.setdefault(out,[]).append((''.join(toks),k))
for kk,v in res.items(): print(kk,len(v),v[:4])
