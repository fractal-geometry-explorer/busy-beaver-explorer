import sys,subprocess,time
from rsim import RSim,Halt
def check(m, targets, jumps=True, quiet=False, keep=1024):
    sim=RSim(m,jumps=jumps); sim.KEEP=keep; ok=True
    for t in targets:
        t0=time.time()
        try: sim.run(t)
        except Halt:
            print('HALT at',sim.steps); 
            out=subprocess.run(['./at',m,str(sim.steps+5)],capture_output=True,text=True).stdout.split()
            print('direct:',out[:2]); return
        el=time.time()-t0
        if sim.steps>3e10: print('reached',sim.steps,'too far for direct check',f'{el:.1f}s jumps',sim.njumps); continue
        s,hp=sim.tape()
        l=len(s)-len(s.lstrip('0')); l=min(l,hp); body=s[l:].rstrip('0'); hp-=l
        out=subprocess.run(['./at',m,str(sim.steps)],capture_output=True,text=True).stdout.split()
        st,off,tp=out[0],int(out[1]),out[2] if len(out)>2 else ''
        # direct: offset from leftmost nonzero cell
        l2=len(body)-len(body.lstrip('0'))
        good = (st=='ABCDEF'[sim.s] and body.strip('0')==tp.strip('0') and (hp-l2)==off)
        ok&=good
        if not quiet or not good: print(sim.steps, 'OK' if good else 'MISMATCH', f'{el:.1f}s rules {sim.nrule} learn {sim.nlearn} jumps {sim.njumps} samples {sim.nsamp} skipped {sim.jumped} items {len(sim.L)+len(sim.R)}')
        if not good:
            print(st,'ABCDEF'[sim.s],off,hp-l2,len(tp),len(body.strip('0'))); break
    return ok
if __name__=='__main__':
    m=sys.argv[1]
    targets=[int(float(x)) for x in sys.argv[2].split(',')]
    check(m,targets,jumps=(sys.argv[3]!="nojump"),keep=int(sys.argv[4]))
