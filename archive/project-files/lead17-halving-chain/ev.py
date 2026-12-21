from tok import *
import sys
def ts(t):
    k,v=t
    return f'{k}{v}' if k!='b' else v
N=int(float(sys.argv[1])); M=int(sys.argv[2])
s=Sim()
while s.steps<N: s.step()
cnt=0
while cnt<M:
    m=s.mode
    if (m=='R' and s.R and s.R[-1][0]=='D') or (m in 'LJ' and s.L and s.L[-1][0]=='S'):
        s.step(); continue
    ctxL=' '.join(ts(t) for t in s.L[-4:]); ctxR=' '.join(ts(t) for t in s.R[-5:][::-1])
    st=s.steps; s.step(); cnt+=1
    print(f'{st:>12} {len(s.L):5d} {m}:{s.q if m=="X" else ""}  {ctxL:>30} | {ctxR:30} -> {s.mode} n={s.steps-st}  {" ".join(ts(t) for t in s.L[-3:])} | {" ".join(ts(t) for t in s.R[-4:][::-1])}')
