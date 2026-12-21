import sys; sys.path.insert(0,'/tmp/w/ctl'); from wctl2 import *
M=([a for a in sys.argv if '_' in a] or [None])[0] or '1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF'
F=int(sys.argv[1]); k=int(sys.argv[2]); q0='ABCDEF'.index(sys.argv[3]) if len(sys.argv)>3 else 0
S={'L':set(),'R':set()}
for line in open('/tmp/w/ctl/fac%d.txt'%F):
    a,v=line.split(); S[a].add(int(v))
X=DEAD
def loc(fs):
    m=(1<<(F-1))-1
    return lambda q,x: (((q<<1)|x)&m) if ((q<<1)|x) in fs else DEAD
def product(f1,tok):
    idx={(0,0):0}; d=[]; todo=[(0,0)]
    while todo:
        st=todo.pop(0); a,b=st; row=[]
        for x in (0,1):
            a2=f1(a,x); b2=tok[b][x] if tok else 0
            if a2==DEAD or b2==DEAD: row.append(DEAD); continue
            n=(a2,b2)
            if n not in idx: idx[n]=len(idx); todo.append(n)
            row.append(idx[n])
        d.append(row)
    return D(d)
TOKR=[[0,3],[2,5],[X,3],[1,4],[X,3],[1,X]]
AL=product(loc(S['L']),None); AR=product(loc(S["R"]),None) if "notok" in sys.argv else product(loc(S["R"]),TOKR)
print('states',len(AL.d),len(AR.d))
r,c,par=run(M,AL,AR,k,q0=q0)
print(F,k,r, len(par) if par else c)
if r!='CLOSED' and c is not None:
    for x in path(par,c)[-10:]: print(show(x))
