import sys,re
from m2model import run
def parse(line):
    t,rest=line[3:].split(' ',1)
    toks=rest.split()
    xs=[];seps=[]
    for i,tok in enumerate(toks):
        if i%2: xs.append(int(tok))
        else: seps.append(tok)
    # seps[0]=prefix wall, seps[i] between xs[i-1] and xs[i], seps[-1] end
    marks=[i for i in range(1,len(xs)) if seps[i] in('00','10')]
    phase={i:(1 if seps[i]=='10' else 0) for i in marks}
    return int(t),xs,marks,phase,seps
lines=[l.rstrip('\n') for l in open(sys.argv[1]) if l.startswith('->') and l.rstrip().endswith(' 0 4 0F0')]
ok=0;bad=0
for a,b in zip(lines,lines[1:]):
    t0,xs,marks,phase,_=parse(a); t1,ys,mk1,ph1,_=parse(b)

    # run() runs until sweeps; stop at first event: re-run with event stop
    # emulate: run returns after loop; we need state after first event
    import m2model
    xs2=list(xs);mk2=list(marks);ph2=dict(phase)
    t,ev=m2model.run1(xs2,mk2,ph2)
    same = (mk2==mk1 and len(xs2)==len(ys))
    d = max(abs(p-q) for p,q in zip(xs2,ys)) if same else None
    if same and d<=8: ok+=1
    else:
        bad+=1
        if bad<=8: print('MISMATCH',t0,ev,'model marks',mk2[-4:],'real',mk1[-4:],'d',d, 'lens',len(xs2),len(ys))
print('ok',ok,'bad',bad)
