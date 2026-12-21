# per round: overflow runs as (n, count, kind) with kind A/B law, or '?' ; plus odd/tail summary
import sys; sys.path.insert(0,'.')
from logs import L
from law import runs, ulist
for k,lg in enumerate(L,1):
    if k<int(sys.argv[1]) or k>int(sys.argv[2]): continue
    out=[]
    for n,Js in runs(lg):
        uA=ulist(n,len(Js)); uB=ulist(n+1,len(Js))
        t='A' if all(4**n-J==u for J,u in zip(Js,uA)) else 'B' if all(4*J+2*(n+1)-9==u for J,u in zip(Js,uB)) else '?'
        out.append('%d%s%d'%(n,t,len(Js)))
    odd=[b[0] for kd,b,a,i in lg if kd=='odd']; tl=[b[0] for kd,b,a,i in lg if kd=='tail']
    print(k, ' '.join(out), '| odd', odd, 'tail', tl)
