import sys, collections
from macro import Macro, Halt, INF
class P(Macro):
    def fs(self, cb):
        R = self.R
        while R[-1] == 1: R.pop(); self.t += 2; cb += 2
        if R[-1] == 0:
            print('FE t=%d cb=%d znext=%s Ltop=%s' % (self.t, cb, R[-2], self.L[-3:]))
        return Macro.fs(self, cb)
    def es(self, r, cb):
        if r % 2 == 0 or r < 3: print('  Es t=%d r=%s cb=%d' % (self.t, r, cb))
        return Macro.es(self, r, cb)
m = P(); N = int(sys.argv[1]); bad = 0
try:
    while m.t < N:
        m.run_ls()
except Halt as e: print('HALT', e, m.t)
