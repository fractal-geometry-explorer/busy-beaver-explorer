"""Batched lazy runs: how far (raw-equivalent steps) each machine gets in a fixed time."""
import sys, time, json, math
from lazy6 import Batched6 as Batched
def spec(x):
    if x=='-': return None
    F,B,l=x.split(','); return (F,B,int(l))
C=[l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
secs=float(sys.argv[2]); out=open(sys.argv[3],'a')
for tm,ls,rs in C:
    z=Batched(tm,spec(ls),spec(rs)); t0=time.time(); r=None; err=None
    try:
        while time.time()-t0<secs and not r: r=z.run_batched(20000)
    except Exception as e: err=repr(e)[:200]
    try: raw=z.rawsteps()
    except Exception as e: raw=0; err=(err or '')+' raw:'+repr(e)[:100]
    lg=round(math.log10(raw),2) if raw>0 else 0
    tl=lambda S: ' '.join(''.join(map(str,c))+(':%d'%p.bit_length() if p else '') for c,p in list(S.tail)[:40])
    rec=dict(tm=tm,L=ls,R=rs,halted=bool(r),err=err,log10_raw=lg,jumps=getattr(z,'jumps',0),iters=getattr(z,'iters',0),
             overflows=[z.Ls.overflows,z.Rs.overflows],Lconc=len(z.Ls.C),Rconc=len(z.Rs.C),Ltail=tl(z.Ls),Rtail=tl(z.Rs),secs=round(time.time()-t0,1))
    out.write(json.dumps(rec)+'\n'); out.flush()
    print(tm,ls,rs,'HALT' if r else '', 'log10 raw %.2f'%lg,'jumps',rec['jumps'],err or '',flush=True)
