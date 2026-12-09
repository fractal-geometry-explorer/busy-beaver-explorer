"""Rare events of the macro model: everything except LS odd/even, Fs z in {1,2,>=4 even}, Ds z=1."""
import sys, collections
from macro import Macro, Halt, INF
rare = collections.Counter(); ex = {}
class P(Macro):
    def note(self, k):
        rare[k] += 1
        ex.setdefault(k, self.t)
    def run_ls(self):
        n = self.n
        if n % 2 == 0 and len(self.L) < 2: self.note(('LSeven-shortL', len(self.L)))
        if n % 2 == 0 and any(x % 2 for x in self.L[-2:]): self.note('LSeven-odd-pop')
        if n % 2 == 1 and n < 3: self.note(('LSodd-small', n))
        return Macro.run_ls(self)
    def fs(self, cb):
        L, R = self.L, self.R
        if cb % 2 == 0: self.note('Fs-even-cb')
        while True:
            z = R[-1]
            if z == 1: R.pop(); self.t += 2; cb += 2; continue
            if z in (2,) or (z >= 4 and z % 2 == 0):
                return Macro.fs(self, cb)
            if z == 0: self.note(('FE', min(cb, 9), min(R[-2], 9)))
            else: self.note(('Fs-odd-z', z))
            return Macro.fs(self, cb)
    def ds(self, cb):
        z = self.R[-1]
        if z != 1: self.note(('Ds', min(z, 99) if z < INF else 'inf', cb % 2))
        if cb % 2: self.note('Ds-odd-cb')
        return Macro.ds(self, cb)
    def es(self, r, cb):
        self.note(('Es', min(r, 99) if r < INF else 'inf', cb % 2))
        return Macro.es(self, r, cb)
m = P(); N = int(sys.argv[1])
try:
    while m.t < N: m.run_ls()
except Halt as e: print('HALT', e, m.t)
print(m.t, m.events, m.hist)
for k, v in sorted(rare.items(), key=lambda x: -x[1]): print(k, v, 'first at', ex[k])
