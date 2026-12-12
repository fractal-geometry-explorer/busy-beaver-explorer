"""How big the overflowing side gets: cells of each side at every overflow, per quarter of the run."""
import sys, json, time, math
from lazy6 import Batched6
from canon import cellsof
sp=lambda x: None if x=='-' else (x.split(',')[0],x.split(',')[1],int(x.split(',')[2]))
cfg=[l.split() for l in open(sys.argv[1]) if l.strip()]; secs=float(sys.argv[2]); out=open(sys.argv[3],'w')
for tm,a,b in cfg:
    z=Batched6(tm,sp(a),sp(b)); last=(0,0); t0=time.time(); rec=[]
    while time.time()-t0<secs:
        if z.run_batched(50): print('HALT',tm); break
        o=(z.Ls.overflows,z.Rs.overflows)
        if o==last: continue
        last=o
        rec.append((len(cellsof(z.Ls)),len(cellsof(z.Rs)),round(math.log10(max(1,z.rawsteps())),1)))
    n=len(rec); q=[rec[i*n//4:(i+1)*n//4] for i in range(4)]
    r=dict(tm=tm,overflows=n,ovf_by_side=[z.Ls.overflows,z.Rs.overflows],log10=rec[-1][2] if rec else 0,
           Lmax=[max(x[0] for x in p) for p in q if p],Rmax=[max(x[1] for x in p) for p in q if p],
           log10_end_of_quarter=[p[-1][2] for p in q if p])
    out.write(json.dumps(r)+'\n'); out.flush(); print(json.dumps(r),flush=True)
