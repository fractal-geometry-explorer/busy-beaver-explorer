import sys, random; ARGS=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fl.py').read().split('random.seed')[0])
from epochmap import epoch_map
R={'0110':'a','0010':'b','1100':'D'}
def toks(X):
    X=X.rstrip('0'); X+='0'*((-len(X))%4); return [R.get(X[i:i+4]) for i in range(0,len(X),4)]
def shape(ts):
    if None in ts: return 'impure'
    w=0; ws=[]
    for t in ts: w+= -1 if t=='D' else 1; ws.append(w)
    n=len(ts)
    if n<17 or any(t=='D' for t in ts[-17:]): return 'top not 17 digits'
    return 'Fmax %d eF %d'%(max([0]+ws[:n-17]), ws[n-18] if n>17 else 0)
def epoch(X):
    _,Z=epoch_map(X); return Z
