import sys, collections, os
sys.path.insert(0, '/mnt/project-files/rule102-endlayer/absint')
import absgraph
from absgraph import *
F, R, N = map(int, sys.argv[1:4])
class Stop(Exception): pass
orig = absgraph.Abs.run
def run(self, log=None, every=5000):
    while self.work:
        k = self.work.popleft(); self.inwork.discard(k)
        self.cur = k; new = self.evalG(k); self.cur = None; self.nev += 1
        if not new <= self.G[k]:
            self.G[k] |= new
            for p in self.gdeps[k]: self.push(p)
        ch = self.g.changed; self.g.changed = set()
        for n in ch:
            for p in self.ddeps.get(n, ()): self.push(p)
        if self.nev >= N:
            global GG; GG = self.g; raise Stop
absgraph.Abs.run = run
try: explore(F, R, log=open(os.devnull,'w'))
except Stop: pass
import gc
g = GG
tok = collections.Counter()
for k, es in g.edges.items():
    for a, c in es: tok[a] += 1
print(len(tok)); print(tok.most_common(80))
lens = collections.Counter(len(k[1]) if k[0]=='W' else 'L' for k in g.edges); print(lens)
