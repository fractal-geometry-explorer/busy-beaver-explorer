import sys
sys.path.insert(0,'/tmp/col')
from scaled import sendS, show, Halt
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
ZW='0110'; R3='1001'*3
CS=set()   # states on known E-cycles (attractors)
def cyc_of(X):
    m=10**9; seen=[]; s=set()
    while X not in s:
        s.add(X); seen.append(X); X,m,_=sendS(X,m,'E')
        while X.startswith(ZW): X=X[4:]
    i=seen.index(X); return seen[i:]
for k in (3,):
    for x in CYC[k][0]: CS.add(x)
def attract(X, N=5000):
    m=10**9; seen={}
    for j in range(N):
        while X.startswith(ZW): X=X[4:]
        if X in CS: return ('ok',X)
        for x in CS:
            if X.startswith(x+R3): return ('ok',x)
        if X in seen:
            return ('new',X)
        seen[X]=j
        try: X,m,st=sendS(X,m,'E')
        except (Halt,AssertionError) as h: return ('BAD',show(X,0)+' '+repr(h)[:40])
    return ('OPEN',show(X,0)[:100])
C=int(sys.argv[1])
todo=list(CS); done=set(); bad=[]; newc=[]
while todo:
    X=todo.pop()
    if X in done: continue
    done.add(X)
    m=10**9; Xc=X
    for c in range(0,C+1):
        if c>0:
            try: Xc,m,_=sendS(Xc,m,'A')
            except (Halt,AssertionError) as h: bad.append(('A',show(X,0),c,repr(h)[:40])); break
        for arr in (False,True):
            Y='11100010'+Xc if arr else Xc
            r=attract(Y)
            if r[0]=='new':
                cy=cyc_of(r[1]); newc.append((show(X,0),c,arr,[show(y,0) for y in cy]))
                for y in cy: CS.add(y); todo.append(y)
            elif r[0]!='ok': bad.append((show(X,0),c,arr,r))
print('cycle states',len(CS),'checked',len(done))
for n in newc: print('new cycle from',n[:3],'len',len(n[3]),n[3][:4])
print('bad',len(bad))
for b in bad[:30]: print(b)
