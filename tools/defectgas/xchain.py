# usage: python3 xchain.py MACHINE L|R STEPS   (plain Python simulation, about 2 minutes per 10^8 steps)
# Real run: every arrival of a left-moving head at 0011 with a 1 under it (pair cell hc), its origin O (where it began
# its leftward travel), the reach of the excursion that follows, and the state of the next head at hc.
import sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from tm import parse
M,dirc,N=sys.argv[1],sys.argv[2],int(sys.argv[3])
T=parse(M)
if dirc=='R': T={k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
t=bytearray(1<<22); p=1<<21; st=0; ld=0; run=0; origin=p; pend=None; out=[]
for n in range(N):
    r=t[p]; tr=T[(st,r)]
    if tr is None: print('HALT',n); break
    w,d,ns=tr
    if d!=ld:
        if ld==1 and run>=8: origin=p
        run=0
    run+=1; ld=d; t[p]=w; p+=d; st=ns
    if pend: pend['reach']=max(pend['reach'],p)
    if d==-1 and t[p-4:p]==b'\x00\x00\x01\x01' and any(t[p-30:p-4]):
        if pend and p==pend['hc']:
            pend.update(next='ABCDEF'[st]+str(t[p]),steps=n-pend['n']); out.append(pend); pend=None
        elif t[p]==1:
            pend=dict(n=n,hc=p,x='ABCDEF'[st],o=origin-p,reach=p)
for e in out:
    print(e['n'],'X',e['x'],'origin +%d'%e['o'],'E1 reach +%d'%(e['reach']-e['hc']),'next at the cell',e['next'],'after',e['steps'],'| E1','past' if e['reach']>=e['hc']+e['o'] else 'short of','the origin')
