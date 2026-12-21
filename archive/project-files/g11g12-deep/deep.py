"""deep run with chain2: logs every event (step, tape length, head offset, state) and the full tape at each cut
(restructure) to OUT.events / OUT.cuts.  usage: deep.py MACHINE TMAX SECONDS OUT [--mirror]"""
import sys, time; sys.path.insert(0,'.')
import chain2
m=sys.argv[1]; tmax=float(sys.argv[2]); secs=float(sys.argv[3]); out=sys.argv[4]
if '--mirror' in sys.argv: m=chain2.mirror(m)
ev=open(out+'.events','w'); cuts=open(out+'.cuts','w')
def log(msg):
    cuts.write('# %s\n' % msg)
    if hasattr(e,'tape') and e.tape:
        cuts.write('%d %s\n' % (e.t, chain2.rle(e.tape, e.h, e.q))); cuts.flush()
e=chain2.Engine(m, log=log)
orig=e.step_engine
t0=time.time()
class Stop(Exception): pass
def se():
    if time.time()-t0>secs: raise Stop()
    ok=orig()
    if ok:
        tape=e.tape; h=e.h; f=min(min(tape),h); l=max(max(tape),h)
        ev.write('%d %d %d %d %s\n'%(e.t,l-f+1,h-f,e.q,''.join(str(tape.get(x,0)) for x in range(f,l+1)))); ev.flush()
    return ok
e.step_engine=se
try: r=e.run(int(tmax))
except Stop: r='time'
print(r, e.t, '%.4g'%e.t, e.halted, 'events', len(e.events), 'excursions', e.excursions, 'direct', e.direct)
