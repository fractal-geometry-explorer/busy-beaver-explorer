"""Jump simulator on per-trip checkpoints: exact simulation of every carry out of the counter, counter rule in between."""
import sys,time
from trip import *
from levels import *
def run(s,log,maxjumps=10**9,wall=1e9,hook=None,trips0=0):
    trips=trips0; nj=0; t0=time.time()
    while nj<maxjumps and not s.halted and time.time()-t0<wall:
        c=run_to_ckpt(s,maxmacro=3*10**6)
        if c is None:
            if s.halted: break
            log.write('NOCKPT in 3e6 macro steps\n'); break
        trips+=1
        L=c[0]
        if hook: hook(s,L,trips)
        sp=split(L)
        if sp is None or not sp[1] and False:
            log.write(f'ck trips~{trips} {L}\n'); continue
        prefix,levels,topt=sp
        cj=cmax(levels,topt)
        if cj<=0:
            log.write(f'ck trips~{trips} {L}\n'); continue
        newL=apply(prefix,levels,topt,cj); trips+=cj; nj+=1
        load(s,parse(newL),[('1',1)],0,0)
        log.write(f'jump {nj} levels {len(levels)+1} trips {trips} {newL}\n'); log.flush()
    if s.halted:
        l,r=dump(s); log.write(f'HALT state {"ABCDEF"[s.st]} trips~{trips} {show(l)} > {show(r)}\n')
    return trips
if __name__=='__main__':
    s=Sim(); run(s,sys.stdout,wall=float(sys.argv[1]))
