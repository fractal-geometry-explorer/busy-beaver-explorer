import sys, time, re
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py')
from rsim import RSim, Halt
M='1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB'
DIG=re.compile(r'0011((?:011)*)')
class R(RSim):
    def edge(self, d):
        if d < 0 and not any('1' in it[0] for it in self.L):
            if self.s == 3 and self.h < 0:
                self.visit()
            self.L.clear() if False else None
            self.buf[0:0] = [0]
            self.h += 1; self.base -= 1
            return
        return super().edge(d)
    def visit(self):
        self.nv=getattr(self,'nv',0)+1
        width=sum(len(w)*c for w,c in self.R)+len(self.buf)
        if width<int(sys.argv[3]):
            tape=''.join(map(str,self.buf))+''.join(w*c for w,c in reversed(self.R))
            t=tape.rstrip('0')
            m=re.fullmatch(r'0*11((?:011)(?:0011(?:011)*)*)',t)
            if m:
                body=m.group(1)
                ds=[1]+[1+len(g)//3 for g in DIG.findall(body[3:])]
                comp=[]
                for d in ds:
                    if comp and comp[-1][0]==d: comp[-1][1]+=1
                    else: comp.append([d,1])
                out.write(f"V {self.steps} {self.nv} k={len(ds)} "+' '.join(f"{d}^{k}" if k>1 else str(d) for d,k in comp)+"\n"); return
            out.write(f"X {self.steps} {self.nv} width={width} {t[:120]}\n"); return
        out.write(f"W {self.steps} {self.nv} width={width}\n")
sim=R(M); sim.KEEP=32
out=open(sys.argv[1],'w'); budget=float(sys.argv[2]); t0=time.time()
mile=10**6
try:
    while time.time()-t0<budget:
        sim.run(mile); mile=int(mile*1.3)
        out.write(f"# reached {sim.steps} jumps {sim.njumps} t={time.time()-t0:.0f}\n"); out.flush()
except Halt:
    out.write(f"HALT {sim.steps}\n")
out.close()
