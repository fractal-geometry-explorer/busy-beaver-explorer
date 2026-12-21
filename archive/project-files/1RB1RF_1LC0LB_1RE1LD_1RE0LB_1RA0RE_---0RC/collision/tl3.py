import sys, random
sys.path.insert(0,'/tmp/col')
src=open('/tmp/col/fclos3.py').read().split('def front')[0]
exec(src)
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
PH=set(CYC[3][0])
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
from collections import Counter
pats=Counter(); other=Counter()
def pat(X):
    ctr=X[:12]; s=X[12:]
    ws=[DEC.get(s[k:k+4],'?'+s[k:k+4]) for k in range(0,len(s),4)]
    return ctr in PH, ws
random.seed(int(sys.argv[1]))
for trial in range(int(sys.argv[2])):
    X=random.choice(sorted(PH)); m=10**6; alpha=1+random.random()
    for k in range(9):
        c=int(alpha*2**k)
        for _ in range(c): X,m,_=send(X,m,'A')
        for _ in range(random.randint(100,140)):
            X,m,_=send(X,m,'E')
            ok,ws=pat(X)
            st=[i for i,w in enumerate(ws) if '*' in w or '?' in w]
            pats[(ok,len(st))]+=1
            if st:
                i=st[0]; other[(ok,' '.join(ws[max(0,i-2):i+2]))]+=1
    print(trial, dict(pats), flush=True)
for k,v in other.most_common(40): print(v,k)
