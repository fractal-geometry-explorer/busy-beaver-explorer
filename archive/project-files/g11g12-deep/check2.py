import sys, subprocess, random
sys.path.insert(0,'.')
from chain2 import Engine
m=sys.argv[1]; tmax=float(sys.argv[2]); k=int(sys.argv[3])
e=Engine(m, *(map(int, sys.argv[4:6]) if len(sys.argv) > 5 else ()))
import os
e.guess_r = bool(os.environ.get("GUESS"))
snaps=[]
orig=e.step_engine
def se():
    ok=orig()
    if ok is not False:
        tape=e.tape; h=e.h
        f=min(min(tape),h); l=max(max(tape),h)
        snaps.append((e.t, h-f, e.q, ''.join(str(tape.get(x,0)) for x in range(f,l+1))))
    return ok
e.step_engine=se
e.run(int(tmax))
print(len(snaps),'events; checking',k)
bad=0
pick=snaps if len(snaps)<=k else snaps[:k//2]+snaps[-(k-k//2):]
for t,ho,q,cells in pick:
    out=subprocess.run(['/tmp/tapeat',m,str(t)],capture_output=True,text=True).stdout.split()
    ok = out[1]==str(t) and int(out[2])==ho and int(out[3])==q and out[4]==cells
    if not ok: bad+=1; print('MISMATCH at',t, out[2:4], ho, q)
print('bad',bad)
