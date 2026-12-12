"""Run the lazy simulator on the machines with an amplifying letter system for a fixed time; record raw-step equivalents."""
import sys, time, json
from lazy3 import Lazy3
M=[("1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE",("F","B",4),None),
   ("1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA",("E","B",4),None),
   ("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE",None,("B","C",4)),
   ("1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE",None,("B","C",4)),
   ("1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---",("C","A",4),("A","C",4)),
   ("1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---",("C","A",4),("A","C",4)),
   ("1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---",("C","A",4),("A","C",4)),
   ("1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE",("E","A",4),("A","E",4)),
   ("1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---",("B","D",4),("D","B",4)),
   ("1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---",("D","B",4),("B","D",4)),
   ("1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---",("D","B",4),("B","D",4)),
   ("1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC",("D","E",4),("E","D",4))]
secs=float(sys.argv[1]); out=open(sys.argv[2],'a')
for tm,ls,rs in M:
    z=Lazy3(tm,ls,rs); t0=time.time(); r=None
    while time.time()-t0<secs and not r: r=z.run(100000)
    raw=z.rawsteps()
    rec=dict(tm=tm, halted=bool(r), lazy_steps=z.steps, raw_equiv=raw, log10_raw=round(len(str(raw))-1+float('0.'+str(raw)[:6]) if raw else 0,2),
             visits=z.visits, overflows=[z.Ls.overflows,z.Rs.overflows], secs=round(time.time()-t0,1),
             Ltail=[(''.join(map(str,c)),p) for c,p in z.Ls.tail][:20], Rtail=[(''.join(map(str,c)),p) for c,p in z.Rs.tail][:20],
             Lconc=len(z.Ls.C), Rconc=len(z.Rs.C))
    out.write(json.dumps(rec)+'\n'); out.flush()
    print(tm, rec['halted'], 'lazy', z.steps, 'raw-equivalent %.3g'%raw, flush=True)
