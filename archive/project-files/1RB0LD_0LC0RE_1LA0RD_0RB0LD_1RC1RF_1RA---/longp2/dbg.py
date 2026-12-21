import re,sys,sim
from parse_units import parse
L=[l for l in open('p2full.txt').read().split('\n') if l.startswith('P2 ')]
for l in L:
    m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',l)
    t,a,lo,left,right=m.groups()
    if left.endswith('001'): continue
    u0,_=parse(left)
    s,st,mn,tape=sim.excursion(left,right)
    n=len(left); after=''.join(str(tape.get(q,0)) for q in range(-n,0))
    u1,_=parse(after)
    def v(b): return (int(b,2) if b else 0, len(b))
    rows=[]
    for x,y in zip(u0,u1):
        for idx in (4,3,2,1):
            if x[idx]!=y[idx]: rows.append('u%dL%d %s->%s d=%+d'%(u0.index(x),4-idx,v(x[idx]),v(y[idx]),v(y[idx])[0]-v(x[idx])[0]))
    print('%.1e'%int(t), '; '.join(rows), '' if len(u0)==len(u1) else 'UNITCOUNT %d->%d'%(len(u0),len(u1)))
