import sys
sys.path.insert(0,'/tmp/col')
from scaled import sendS, show, Halt
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
STD={}
for k,(c,d) in CYC.items():
    for i,x in enumerate(c): STD[x]=(k,i)
def eflow(X, N=20000):
    m=10**9; seen={}
    for j in range(N):
        if X in STD: return ('std',STD[X],j)
        if X in seen: return ('cyc',len(X)//4,j-seen[X][0],(m-seen[X][1]))
        seen[X]=(j,m)
        try: X,m,st=sendS(X,m,'E')
        except (Halt,AssertionError) as h: return ('BAD',repr(h)[:60])
    return ('open',len(X)//4)
K=int(sys.argv[1]); C=int(sys.argv[2])
for i in range(len(CYC[K][0])):
    row=[]
    X=CYC[K][0][i]; m=10**9
    for c in range(1,C+1):
        try: X,m,st=sendS(X,m,'A')
        except (Halt,AssertionError) as h: row.append('A-BAD'); break
        r=eflow(X)
        row.append(r[0] if r[0]!='std' else 'S%d'%r[1][0] if r[1][0]!=K else 's')
        if r[0]=='cyc': row[-1]='c%d/%d'%(r[1],r[2])
    print(i, ' '.join(row))
