import sys, random, collections; sys.path.insert(0,'/home/user/work/port')
import fx14, cross14c
from vis14 import cells, HD, ST
from cen14 import enc
rnd = random.Random(11)
def run(flags, junk, w, T, vbits, lim=10**6):
    left = enc(T) + junk + '100' * w
    c = fx14.setup_c(left, fx14.HDR[flags], vbits); fx14.learn_all(c)
    base = c.lo; tab = c.tab; steps = 0; first = True; nvis = 0
    while steps < lim:
        if c.state == ST and not c.get(c.pos - 1) and cells(c, c.pos, c.pos + 11) in HD:
            if not first:
                nvis += 1
                fl = cells(c, c.pos, c.pos + 11); fl = fl[7] + fl[9]
                L, bits, tail = fx14.snap(c)
                d, jk, A = cross14c.canon(L, T)
                mt = c.match(); k = -1
                if mt and mt[0] == 'tick' and mt[2][0] == '0':
                    lc = mt[1]; k = min((1 << lc[0]) - 1 - lc[1], mt[3])
                if k > 0 or (A and set(A) == {'1'}) or jk == '' or (A == '' and jk == '1'):
                    return (fl, d, jk, A, bits, tail, nvis, steps)
            first = False
        i = c.pos + c.off
        if i < 1 or i >= len(c.c) - 1: c.grow(); i = c.pos + c.off
        tr = tab[2 * c.state + c.c[i]]
        if tr is None: return ('HALT',)
        c.c[i] = tr[0]; c.pos += tr[1]; c.state = tr[2]; steps += 1
        c.lo = min(c.lo, c.pos); c.hi = max(c.hi, c.pos)
    return ('LIM',)
def vdiff(old, new):
    for m in range(0, 8):
        for k in range(0, len(new) + 1):
            if new[k:] == old[m:]: return (m, ''.join('1' if b else '0' for b in new[:k]))
    return None
def outcome(flags, junk, w, p, trials=8):
    outs = set()
    for t in range(trials):
        X0 = '1' + ''.join(rnd.choice('01') for _ in range(9))
        T = X0 + p[::-1]
        vb = [rnd.randint(0, 1) for _ in range(30)] + [1]
        r = run(flags, junk, w, T, vb)
        if len(r) < 3: outs.add(r); continue
        fl, d, jk, A, bits, tail, nvis, steps = r
        if d > len(p): outs.add(('TOUCH',)); continue
        outs.add((fl, d, jk, A, vdiff(vb, bits), tail, nvis))
    return outs
def explore(flags, junk, w, maxlen):
    todo = ['0', '1']; res = []
    while todo:
        p = todo.pop(0)
        o = outcome(flags, junk, w, p)
        if len(o) == 1 and ('TOUCH',) not in o: res.append((p, o.pop()))
        elif len(p) < maxlen and not any(x[0] in ('HALT','LIM') for x in o if len(x) < 3): todo += [p + '0', p + '1']
        else: res.append((p, 'OPEN' if all(len(x) > 1 for x in o) or ('TOUCH',) in o else o))
    return res
if __name__ == '__main__':
    for p, o in explore(sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])):
        if o == 'OPEN': continue
        print(p[::-1].rjust(10), o)
