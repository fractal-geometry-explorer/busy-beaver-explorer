import sys, time, re
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py')
from rsim import RSim, Halt
M='1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB'
sim=RSim(M); sim.KEEP=32
out=open(sys.argv[1],'w'); budget=float(sys.argv[2]); t0=time.time()
DIG=re.compile(r'0011((?:011)*)')
def leftmost1(s):
    pos=s.base
    for w,c in s.L:
        if '1' in w: return pos+w.index('1')
        pos+=len(w)*c
    return None
cnt=[0]
def on_sample(s):
    lm=leftmost1(s)
    if lm is None or s.lastleft > lm-3: 
        # left turn happened at/left of the leftmost 1: a left-end visit
        items=s.L+s.R[::-1]
        # describe as run-length of words, merging, without expanding big runs
        desc=[]
        for w,c in items:
            if desc and desc[-1][0]==w: desc[-1][1]+=c
            else: desc.append([w,c])
        width=sum(len(w)*c for w,c in items)
        if width<3e6:
            buf=''.join(map(str,s.buf))
            tape=''.join(w*c for w,c in s.L)+buf+''.join(w*c for w,c in reversed(s.R))
            t=tape.strip('0')
            m=re.fullmatch(r'11((?:011)(?:0011(?:011)*)*)',t)
            if m:
                body=t[2:]
                ds=[1]+[1+len(g)//3 for g in DIG.findall(body[3:])]
                # compress
                comp=[]
                for d in ds:
                    if comp and comp[-1][0]==d: comp[-1][1]+=1
                    else: comp.append([d,1])
                out.write(f"V {s.steps} k={len(ds)} "+' '.join(f"{d}^{k}" if k>1 else str(d) for d,k in comp)+"\n"); return
        out.write(f"X {s.steps} width={width} items={len(desc)} "+' '.join(f"{w}^{c}" if c>1 else w for w,c in desc[:40])[:400]+"\n")
sim.on_sample=on_sample
mile=10**8
try:
    while time.time()-t0<budget:
        sim.run(mile); mile=int(mile*1.3)
        out.write(f"# reached {sim.steps} jumps {sim.njumps} t={time.time()-t0:.0f}\n"); out.flush()
except Halt:
    out.write(f"HALT {sim.steps}\n")
out.close()
