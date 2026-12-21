import sys
sys.path.insert(0,'/tmp/w/py')
from cparse import parse, fmt
for line in open(sys.argv[1]):
    x=line.split(); t=x[1]; lo=int(x[2]); pos=int(x[3]); st=x[4]; tp=x[6]
    i=pos-lo; left=tp[:i]; right=tp[i:]
    print('t=%s..e%d engine %s at %d, left len %d right len %d'%(t[:5],len(t)-1,st,pos,len(left),len(right)))
    best=None
    for drop in range(0,4):
        for s0 in ['D0','D1','D2a','D2b']:
            c,regs=parse(left[:len(left)-drop] if drop else left, s0)
            if best is None or c>best[0]: best=(c,drop,s0,regs)
    c,drop,s0,regs=best
    print('  best: drop %d (%s) start %s covers %d of %d; rest at left end: %r'%(drop,left[len(left)-drop:],s0,c+drop,len(left),left[:len(left)-drop-c][-40:]))
    print('  regions:', fmt(regs)[:600])
    print('  right:', right[:150])
