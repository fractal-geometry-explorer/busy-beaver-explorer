"""Run the abstract fixpoint until the first token bigram that no BFS tail has; show how it was made."""
import sys, collections, os, pickle
sys.path.insert(0, '/mnt/project-files/rule102-endlayer/absint')
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
import absgraph
from absgraph import *
from absint import cls
F, R = map(int, sys.argv[1:3]); SKIP = int(sys.argv[3]) if len(sys.argv) > 3 else 0
seen = pickle.load(open('/mnt/project-files/rule102-endlayer/seen300k.pkl', 'rb'))
BG = set()
for t in seen:
    c = [cls(x) for x in t]; BG |= set(zip(c, c[1:]))
class Stop(Exception): pass
CUR = {}
oc = absgraph.Graph.cons
nj = [0]
def cons(self, a, ck):
    if ck is not None and (a, self.front(ck)[0]) not in BG:
        nj[0] += 1
        if nj[0] > SKIP:
            CUR['junk'] = (a, ck); CUR['g'] = self
            raise Stop
    return oc(self, a, ck)
absgraph.Graph.cons = cons
orun = absgraph.Abs.run
def run(self, log=None, every=5000):
    CUR['A'] = self
    return orun(self, log, every)
absgraph.Abs.run = run
oe = absgraph.Abs.evalG
def evalG(self, q):
    CUR['q'] = q
    return oe(self, q)
absgraph.Abs.evalG = evalG
try: explore(F, R, log=open(os.devnull, 'w'))
except Stop: pass
def show(k):
    return k if k[0] == 'W' else ('L', k[1], '...', k[2], k[3])
def words(g, k, n=3, depth=0, lim=12):
    """a few concrete-class words of node k"""
    if k is None: return [()]
    if depth > lim: return [('...',)]
    out = []
    for a, c in list(g.edges[k])[:n]:
        for w in words(g, c, 1, depth + 1, lim):
            out.append((a,) + w)
    return out
A = CUR['A']; g = CUR['g']
print('junk bigram', CUR['junk'][0], 'before node', show(CUR['junk'][1]))
q = CUR['q']
print('while evaluating G of node', show(q))
for w in words(g, q, 6): print('   e.g.', w)
print('G of node so far:', len(A.G[q]))
