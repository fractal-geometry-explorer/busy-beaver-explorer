"""Symbolic visit map of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- derived from the machine: run wordsim to the
K-th left-end C visit, make every count >= 20 a variable (laptool.Sym), run to the next visit, print the new tape
with affine counts and the constraints under which the same visit happens.  usage: python3 m3_symvisit.py K"""
import sys
import laptool as lt
from laptool import Sym, Form
from visits import visits
M = '1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---'
K = int(sys.argv[1])
for i, s in enumerate(visits(M, ['010', '10'], 'L', K + 1, 2)):
    pass
names = []
for side in (s.L, s.R):
    for it in side:
        if not isinstance(it[1], Sym) and it[1] >= 20:
            v = 'x%d' % len(names); names.append((v, it[1])); it[1] = Sym(it[1], Form(0, {v: 1}))
print('hub:', s.show())
del lt.LOG[:]
s.steps = Sym(0, Form(0))
prev = True
while True:
    s.step()
    e = not s.L and s.q == 2
    if e and not prev: break
    prev = e
def f(it):
    w, c = it; return ''.join(map(str, w)) + ('^(%s)' % lt.form(c) if not (isinstance(c, int) and c == 1) else '')
print('next:', ' '.join(f(i) for i in s.L), 'C>', ' '.join(f(i) for i in reversed(s.R)))
print('steps:', lt.form(s.steps))
print('constraints:'); [print('  ', c) for c in lt.simplify(lt.LOG)]
