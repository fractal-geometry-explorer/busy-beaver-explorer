import sys, os, faulthandler; os.environ['ZMAX']='4'; sys.path.insert(0,'.')
import explore7 as X
from bbtools.symtm import Lin
import pickle
rd, nest = pickle.load(open('/tmp/ck7/state.pkl','rb')); X.NEST.update(nest)
for _ in range(2):
    for k,(u,a) in X.NEST.items(): X.add_chain2('N%d'%abs(hash(k)),u,a)
faulthandler.dump_traceback_later(60, exit=True)
import bbtools.symtm as SM
orig=SM._unroll_front
def uf(seq):
    if seq and isinstance(seq[0], SM.Rep) and (seq[0].n.k > 1000 or len(seq[0].word)==0): print('BIGREP', seq[0], seq[:5]); raise SystemExit
    return orig(seq)
SM._unroll_front=uf
kind=('SW',3,(0,1,0,1,0,1,0,1,X.Rep(X.P01x3, Lin('p')+1)),False)
for ss in [frozenset([('T4',0,1)]), frozenset([('S',1,0)]), frozenset([('E0',0,1)])]:
    r=X.run_move2(kind,(),ss); print(len(r))
