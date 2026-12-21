import sys, time, faulthandler; sys.path.insert(0,".")
faulthandler.dump_traceback_later(45, repeat=True)
import chain2
m=chain2.mirror(sys.argv[1]); e=chain2.Engine(m, int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), log=lambda *a: None); t0=time.time()
orig=e.step_engine; last=[0]
def se():
    r=orig()
    if time.time()-last[0]>8:
        last[0]=time.time()
        print('%.0fs t=%.3g ev=%d exc=%d rhochg=%d oracles=%d ropes=%d nodes=%d Lmemo=%d Rmemo=%d Rbl=%d J=%d flush=%d cc=%d fails=%s'%(time.time()-t0,e.t,len(e.events),e.excursions,e.rho_changes,e.oracles,len(e.R.kind),len(e.ninfo),len(e.memo),sum(len(x) for x in e.Rs.memo),len(e.Rs.blocks),e.J,e.flushes,e.core_changes,dict(e.fails.most_common(3))),flush=True)
    if time.time()-t0>float(sys.argv[2]): raise SystemExit
    return r
e.step_engine=se
e.run(10**300)
