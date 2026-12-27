"""python3 sweep.py LIST "n,W,tag n,W,tag ..." CAP SECONDS   (one line per machine, 4 processes)"""
import sys,time,multiprocessing as mp
import nglp
CONF=[tuple(map(int,c.split(','))) for c in sys.argv[2].split()]; CAP=int(sys.argv[3]); LIM=float(sys.argv[4])
def f(m):
    out=[];t0=time.time()
    for n,W,t in CONF:
        try: r=nglp.decide(m,n,W,t,CAP,LIM)[0]
        except Exception as e: r='ERR '+repr(e)
        out.append(r)
        if r.startswith(('PROVED','HALTS')): return m,f'{r} n={n} W={W} tag={t}',round(time.time()-t0,1)
    return m,' ; '.join(out),round(time.time()-t0,1)
if __name__=='__main__':
    ms=[l.split()[0] for l in open(sys.argv[1]) if l.strip()]
    with mp.Pool(4) as p:
        for r in p.imap_unordered(f,ms): print(*r,sep='\t',flush=True)
