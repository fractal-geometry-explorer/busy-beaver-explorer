"""The A-to-A case split of any table of the R03 cursor core (generalises py/macro.py): from state A reading 0 or 1,
run until state A again, branching on every unread cell.  usage: python3 split.py MACHINE  (in the core frame,
e.g. 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---).  Lines are  left A>head right  ->  result  [steps]."""
import sys
def parse(M):
    T={}
    for i,g in enumerate(M.split('_')):
        s='ABCDEF'[i]
        for r in (0,1):
            t=g[3*r:3*r+3]
            T[(s,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
    return T
def sim(T,W,X,head,lim=2000):
    n=len(W); tape=list(W)+[head]+list(X); h=n; st='A'; steps=0
    while True:
        if h<0: return ('needL',)
        if h>=len(tape): return ('needR',)
        if steps and st=='A': return ('A',h,tape,steps)
        if steps>lim: return ('loop',)
        tr=T[(st,tape[h])]
        if tr is None: return ('halt',h,tape,steps)
        w,d,st=tr; tape[h]=w; h+=d; steps+=1
def split(T,head,MAXK=10,MAXW=14):
    out=[]
    def rec(W,X):
        r=sim(T,W,X,head)
        if r[0]=='needR':
            if len(X)>MAXK: out.append((W,X,('trunc',))); return
            for b in (0,1): rec(W,X+[b])
        elif r[0]=='needL':
            if len(W)>MAXW: out.append((W,X,('truncL',))); return
            for b in (0,1): rec([b]+W,X)
        else: out.append((W,X,r))
    rec([],[]); return out
S=lambda l:''.join(map(str,l))
M=sys.argv[1]; T=parse(M)
for head in (0,1):
  for W,X,r in split(T,head):
    if r[0]=='A': h,t=r[1],r[2]; res=f'{S(t[:h])} A>{t[h]} {S(t[h+1:])}   [{r[3]}]'
    elif r[0]=='halt': res='HALT'
    else: res=r[0]
    print(f'{S(W)} A>{head} {S(X)}  ->  {res}')
