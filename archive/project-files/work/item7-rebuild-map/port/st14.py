import sys, random; sys.path.insert(0,'/home/user/work/port')
import fx14, cross14c, xb2
from vis14 import cells, HD, ST, rb
from cen14 import enc
def first(N, n, a, b):
    T = bin(N)[2:]; left = enc(T); H = "0110101%d1%d1" % (a, b)
    c = rb.setup(left + "0" + H + "11" * n + "1", len(left) + 1); fx14.learn_all(c)
    base = c.lo; tab = c.tab; steps = 0
    while steps < 10**6:
        i = c.pos + c.off
        if i < 1 or i >= len(c.c) - 1: c.grow(); i = c.pos + c.off
        tr = tab[2 * c.state + c.c[i]]
        if tr is None: return 'HALT'
        c.c[i] = tr[0]; c.pos += tr[1]; c.state = tr[2]; steps += 1
        c.lo = min(c.lo, c.pos); c.hi = max(c.hi, c.pos)
        if c.state == ST and not c.get(c.pos - 1) and cells(c, c.pos, c.pos + 11) in HD:
            fl = cells(c, c.pos, c.pos + 11); fl = fl[7] + fl[9]
            L, bits, tail = fx14.snap(c)
            d, jk, A = cross14c.canon(cells(c, base, c.pos - 1), T)
            return (fl, d, jk, A, ''.join('1' if x else '0' for x in bits), tail, steps)
rnd = random.Random(3)
for a in (1, 0):
  for b in (0, 1):
    for t in range(6):
        N = (1 << 12) | rnd.getrandbits(12); n = 14
        print(a, b, bin(N)[2:], first(N, n, a, b))
