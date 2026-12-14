"""Base calls of the sweep map at the left end, simulated directly.

A base call (e, m, j): the tape 0^inf 1^(3e) 0 [1^(3m+2) 0] 1^(3j+1) 000..., the head on the first 0 after the tail in
the round-trip state. Prints, for each (m, e), the shift (cells moved right when the round trip ends: 3 is aligned)
for j = 0..9.

usage (from this folder): python3 basesim.py MACHINE
"""
import sys
import sweepmap as S
M=sys.argv[1]; T=S.parse(M); rt=S.MACHINES[M]['rt']
def bsim(e,popped,j,maxsteps=10**7):
    blocks=list(reversed(popped))  # popped order: m then x ; tape order x, m
    cells=[1]*(3*e)+[0]
    for k in blocks: cells+=[1]*(3*k+2)+[0]
    cells+=[1]*(3*j+1)
    off=50; t={i+off:c for i,c in enumerate(cells)}; p=len(cells)+off; start=p; st=rt; n=0; minp=p
    while True:
        tr=T[(st,t.get(p,0))]
        if tr is None: return ('HALT',n)
        w,d,st=tr; t[p]=w; p+=d; n+=1; minp=min(minp,p)
        if n>maxsteps: return ('timeout',)
        if st==rt and p>start and t.get(p,0)==0 and t.get(p+1,0)==0 and t.get(p+2,0)==0 and t.get(p-1,0)==1:
            break
    s=''.join(str(t.get(i,0)) for i in range(min(t),p))
    s=s.lstrip('0'); lead=len(''.join(str(t.get(i,0)) for i in range(min(t),p)))-len(s)
    parts=s.split('0')
    return ('ret', p-start, n, 'left moved %d'%(minp-off), [len(x) for x in parts])
for pp in [(), (0,), (1,), (2,), (3,), (4,), (5,), (6,)]:
    print('m =', pp[0] if pp else 'none')
    for e in [1, 3, 5, 7, 9, 11]:
        row = []
        for j in range(10):
            r = bsim(e, pp, j)
            row.append(str(r[1]) if r[0] == 'ret' else r[0])
        print('  e=%2d' % e, ' '.join(row))
