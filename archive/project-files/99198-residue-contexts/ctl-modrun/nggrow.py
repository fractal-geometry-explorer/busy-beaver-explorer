import sys
from ngctl import NSide, load, parse, M, concrete, search, path
from collections import deque
K=int(sys.argv[1]); n=int(sys.argv[2]); fn=sys.argv[3]; n0=int(sys.argv[4]); rounds=int(sys.argv[5])
import json,os
g=load(fn,n); T=parse(M)
if len(sys.argv)>6 and os.path.exists(sys.argv[6]):
    d=json.load(open(sys.argv[6])); g={0:set(map(tuple,d['0'])),1:set(map(tuple,d['1']))}
FORBID=int(sys.argv[8]) if len(sys.argv)>8 else 1
LIM=int(float(sys.argv[7])) if len(sys.argv)>7 else 4*10**6
def why(side, st, ev):
    win,q=st; hist,op,z=q
    if op is not None and ev==0:
        return ('gram',(hist+(op,))[-n:])
    return ('other',q,ev)
for it in range(rounds):
    L=NSide(K,n,g[0],None); R=NSide(K,n,g[1],None)
    s,left,right=concrete(n0)
    st=(s,L.abs(left),R.abs(right))
    seen,bad,res=search(L,R,T,[st],limit=LIM)
    halts=[b for b in bad if b[0]=='HALT']
    print('round',it,res,'configs',len(seen),'bad',len(bad),'halts',len(halts),'grams',len(g[0]),len(g[1]),flush=True)
    if halts:
        b=halts[0]
        for c in path(seen,b[1])[-40:]:
            s_,(lw,lq),(rw,rq)=c
            print('  ',chr(65+s_),'L',lq,''.join(map(str,lw[::-1])),'|',''.join(map(str,rw)),rq)
        break
    if not bad: print('CLOSED'); break
    new={0:set(),1:set()}; other=set()
    for b in bad:
        kind,c,x=b[0],b[1],b[2]
        s_,l,r=c
        # recompute what failed
        if kind=='Lpush':
            w=T[s_][x][0]; win,q=l; ev=win[-1]
            y=why(L,l,ev)
            if y[0]=='gram': new[0].add(y[1])
            else: other.add(('L',y))
        else:
            # right pushes: find which push failed
            pr=[(x2,r2) for x2,r2 in R.pops(r) if x2==x]
            for x2,r2 in pr:
                w=T[s_][x][0]
                win,q=r2; ev=win[-1]
                if R.delta.get((q,ev)) is None:
                    y=why(R,r2,ev)
                    if y[0]=='gram': new[1].add(y[1])
                    else: other.add(('R',y))
                else:
                    r3=R.push(r2,w)
                    for yy,l2 in L.pops(l):
                        win3,q3=r3; ev3=win3[-1]
                        if R.delta.get((q3,ev3)) is None:
                            y=why(R,r3,ev3)
                            if y[0]=='gram': new[1].add(y[1])
                            else: other.add(('R',y))
    bad8=[gm for gm in new[0] if any(c%3==2 and c>2 or c==2 for c in gm if c!=0)]
    print('  add',len(new[0]),len(new[1]),'other',list(other)[:5],'left grams with a run 2 mod 3:',bad8[:5],flush=True)
    if bad8 and FORBID:
        new[0]-=set(bad8)
        print('  (forbidden, not added)',flush=True)
    if not new[0] and not new[1]: print('STUCK'); break
    g[0]|=new[0]; g[1]|=new[1]
    if len(sys.argv)>6: json.dump({'0':sorted(g[0]),'1':sorted(g[1])},open(sys.argv[6],'w'))
