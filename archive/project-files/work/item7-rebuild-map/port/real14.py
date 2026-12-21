import sys, random, collections; sys.path.insert(0,'/home/user/work/port'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/py')
import fx14, cross14c, closed
from vis14 import cells, HD, ST, rb
from cen14 import enc
def trace(N, n, a, b, lim=10**7):
    T = bin(N)[2:]
    left = enc(T); H = "0110101%d1%d1" % (a, b)
    c = rb.setup(left + "0" + H + "11" * n + "1", len(left) + 1); fx14.learn_all(c)
    base = c.lo; tab = c.tab; steps = 0; out = []
    while steps < lim:
        if c.state == ST and not c.get(c.pos - 1) and cells(c, c.pos, c.pos + 11) in HD:
            fl = cells(c, c.pos, c.pos + 11); fl = fl[7] + fl[9]
            L = cells(c, base, c.pos - 1)
            d, junk, A = cross14c.canon(L, T)
            mt = c.match()
            Rr = cells(c, c.pos + 11, c.hi + 1).rstrip('0')
            k = -1
            if mt and mt[0] == 'tick' and mt[2][0] == '0':
                lc = mt[1]; k = min((1 << lc[0]) - 1 - lc[1], mt[3])
            out.append((fl, d, junk, A, k))
            if steps > 0 and junk == '' and mt and mt[0] == 'tick' and Rr.endswith('1') and mt[3] == 0: return out + ['END']
            if junk == '10' and steps > 0: return out + ['J']
            if k > 0:
                c.jump(mt[1], mt[2], mt[3], mt[4]); steps += 1; continue
        i = c.pos + c.off
        if i < 1 or i >= len(c.c) - 1: c.grow(); i = c.pos + c.off
        tr = tab[2 * c.state + c.c[i]]
        if tr is None: return out + ['HALT']
        c.c[i] = tr[0]; c.pos += tr[1]; c.state = tr[2]; steps += 1
        c.lo = min(c.lo, c.pos); c.hi = max(c.hi, c.pos)
    return out + ['LIM']
def short(o):
    return ' '.join(f"{x[0]}:{x[2] or '_'}/{len(x[3])}{'+' if x[4] > 0 else ''}" if isinstance(x, tuple) else x for x in o)
if __name__ == '__main__':
    rnd = random.Random(int(sys.argv[2])); B = int(sys.argv[3]); cnt = collections.Counter()
    for t in range(int(sys.argv[1])):
        b = rnd.randint(0, 1); N = (1 << B) | rnd.getrandbits(B)
        s = closed.eat(b, N)[0]
        o = trace(N, B + 1, 1, b)
        cnt[(b, short(o[1:]))] += 1
    for k, v in sorted(cnt.items(), key=lambda kv: -kv[1])[:int(sys.argv[4])]: print(v, k)
