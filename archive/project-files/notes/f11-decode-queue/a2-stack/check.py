# compare gstep configs with the TM run: each gstep config's tape must appear in order
from gstep import *
M="1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA"
T={}
for s,g in enumerate(M.split('_')):
    for r in range(2):
        x=g[3*r:3*r+3]; T[(s,r)]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
def tm_cfg_str(tape,p,st):
    ks=[k for k,v in tape.items() if v]
    lo=min(ks+[p]); hi=max(ks+[p])
    return (st, ''.join(str(tape.get(i,0)) for i in range(lo,hi+1)), p-lo)
def g_cfg_str(mode,gL,GR):
    L=enc(gL); R=enc(GR)
    if mode=='MD':  # (encGen gL) <{sD} (encGen GR): head on first cell of R? check
        cells=list(reversed(L))+R; hp=len(L)-1; st=3
    else:
        cells=list(reversed(L))+R; hp=len(L); st=0 if mode=='MA' else 5
    s=''.join(map(str,cells)); lz=len(s)-len(s.lstrip('0')); s2=s.strip('0')
    return (st,s2,hp-lz)
tape={};p=0;st=0;steps=0
cfg=START; seen=0
targets=set()
# run TM, compare at each step with next expected config
exp=g_cfg_str(*cfg)
import sys
N=int(float(sys.argv[1]))
for steps in range(N):
    c=tm_cfg_str(tape,p,st)
    # normalize: strip zeros
    s=c[1]; lz=len(s)-len(s.lstrip('0')); c=(c[0],s.strip('0'),c[2]-lz)
    if c==exp:
        seen+=1; cfg=gstep(*cfg)
        if cfg is None: print('gstep none'); break
        exp=g_cfg_str(*cfg)
    r=tape.get(p,0); tr=T[(st,r)]
    if tr is None: print('halt'); break
    w,d,st=tr; tape[p]=w; p+=d
print('matched',seen,'gsteps in',N,'TM steps')
