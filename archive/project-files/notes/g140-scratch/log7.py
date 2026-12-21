import sys, time
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py')
from rsim import RSim, Halt
M='1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB'
sim=RSim(M); sim.KEEP=32
out=open(sys.argv[1],'w'); budget=float(sys.argv[2]); t0=time.time()
last=[0]
def on_sample(s):
    if s.nsamp % int(sys.argv[3]) and s.steps < 1e11: pass
    its=s.L+s.R[::-1]
    desc=[]
    for w,c in its:
        if '1' not in w: continue
        if desc and desc[-1][0]==w: desc[-1][1]+=c
        else: desc.append([w,c])
    big=[(w,c) for w,c in desc if c>=3]
    out.write(f"{s.steps} {s.s} n={len(desc)} " + ' '.join(f"{w}^{c}" if c>1 else w for w,c in desc[:60]) + (" ..." if len(desc)>60 else "") + "\n")
sim.on_sample=on_sample
mile=10**9
try:
    while time.time()-t0<budget:
        sim.run(mile); mile=int(mile*1.5)
        out.write(f"# reached {sim.steps} jumps {sim.njumps} t={time.time()-t0:.0f}\n"); out.flush()
except Halt:
    out.write(f"HALT {sim.steps}\n")
out.close()
