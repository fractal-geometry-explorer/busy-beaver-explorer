import sys, subprocess, re, engine
from eng import MACH
M=sys.argv[1]; N=float(sys.argv[2])
e0,st0=MACH[M]; engine.T[('E',0)]=(1,1 if e0[1]=='R' else -1,e0[2])
from tok import norm, cells
from skip import Sim5
e=engine.Eng(); e.st=st0; e.run_event(); s=Sim5(); s.compress(norm([([x[0]] if type(x) is list else x) for x in reversed(e.R)])); s.steps=e.steps; s.rounds=1
while s.steps<N: s.step_any()
while s.jump_if() or s.pure_jump(): pass
s.explicit()
S=s.steps; mine=cells(s.full()).strip('0')
out=subprocess.run(['/tmp/tmrun',M,str(S),'every',str(S)],capture_output=True,text=True).stdout.strip().split('\n')
line=[l for l in out if l.split()[0]==str(S)][-1]
cs=[]; hs=None
for tok in line.split()[1:]:
    m=re.fullmatch(r'(?:([A-F])>)?([01])(?:\^(\d+))?',tok)
    if m.group(1): hs=m.group(1)
    cs.append(m.group(2)*int(m.group(3) or 1))
c=''.join(cs).strip('0')
print(M, 'step', S, 'round', s.rounds, 'head state', hs, 'tapes equal:', c==mine, len(c), len(mine), 'jumps', s.jumps, s.tjumps, 'skips', s.skips)
