import sys, subprocess
from nestrule import *
from nest import parse
def naive(tm, N):
    T = parse(tm); tape = {}; p = 0; q = 0
    for i in range(N):
        tr = T[(q, tape.get(p, 0))]
        if tr is None: return None
        w, d, nq = tr; tape[p] = w; p += d; q = nq
    return tape, p, q
tm = sys.argv[1]; M = int(sys.argv[2])
s = RNest(tm)
s.run(M)
left, right = s.tape()
st = s.steps
r = naive(tm, st)
tape, p, q = r
# boundary model: head facing d. TM head cell: if d==1 it's right[0]; if d==-1 it's left[-1]
if s.d == 1: hp = p; base = p - len(left)
else: hp = p; base = p + 1 - len(left)
cells = {}
for i, c in enumerate(left + right): cells[base + i] = c
ok = all(cells.get(k, 0) == v for k, v in tape.items()) and all(tape.get(k, 0) == v for k, v in cells.items()) and q == s.q
print(tm, 'macro', s.nmacro, 'steps', st, 'ok', ok, 'words', len(s.words))
