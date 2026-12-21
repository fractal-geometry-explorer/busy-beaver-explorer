import sys, pds, itertools, time
tm=sys.argv[1]; side=sys.argv[2]; K=int(sys.argv[3]); states=sys.argv[4]
m=pds.Machine(tm)
# exact side = blank side. side='R' means blank right side (stack on right) -> mirror so wall on left
if side=='R': m=m.mirror()
for q in states:
    t=time.time()
    ds=[''.join(x) for x in itertools.product('01',repeat=K)]
    starts=[(q, ds, pds.stack_nfa(['0']))]
    rel,ev,halts=pds.poststar(m,K,starts)
    nctl=len({(p[1],p[2]) for (p,g,qq) in rel if p[0]=='c'})
    print(q,'K',K,'halt' if halts else 'NOHALT', len(rel), nctl, round(time.time()-t,1), flush=True)
