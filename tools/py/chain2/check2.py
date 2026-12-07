"""compare the tape at engine events (and after each fallback) with plain C simulation.
usage: gcc -O2 -Itools/c -o tapeat tools/c/tapeat.c && TAPEAT=./tapeat python3 check2.py MACHINE TMAX K"""
import sys, subprocess, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from chain2 import Engine
m=sys.argv[1]; tmax=float(sys.argv[2]); k=int(sys.argv[3])
e=Engine(m)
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
    out=subprocess.run([__import__('os').environ.get('TAPEAT','./tapeat'),m,str(t)],capture_output=True,text=True).stdout.split()
    ok = out[1]==str(t) and int(out[2])==ho and int(out[3])==q and out[4]==cells
    if not ok: bad+=1; print('MISMATCH at',t, out[2:4], ho, q)
print('bad',bad)
