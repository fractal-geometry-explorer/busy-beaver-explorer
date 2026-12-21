import sys, time; sys.path.insert(0,'.')
import chain2
e=chain2.Engine(sys.argv[1]); t0=time.time()
orig=e.step_engine
class S(Exception): pass
def se():
    if time.time()-t0>float(sys.argv[2]): raise S()
    return orig()
e.step_engine=se
try: e.run(10**300)
except S: pass
print('t %.3g'%e.t,'ropes',len(e.R.kind),'nodes',len(e.ninfo),'Lmemo',len(e.memo),'Rmemo',[len(m) for m in e.Rs.memo][:50], 'Rblocks', len(e.Rs.blocks))
