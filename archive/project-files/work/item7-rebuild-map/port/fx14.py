"""Explorer of the 14216 reading: from a clean reading state (flags, suf) over digits p (low first) with a random
untouched rest X0 above, run (tick phases jumped) to the first clean visit that has not touched X0, or to a junction
form, and report it."""
import sys, random, collections; sys.path.insert(0,'/home/user/work/port')
import vis14
from vis14 import rb, cells, HD, ST
from cen14 import enc
HDR = {f: "0110101%s1%s1" % (f[0], f[1]) for f in ('00','01','10','11')}
def setup_c(left, H, vbits):
    R = ''.join('01' if v else '11' for v in vbits) + '1'
    c = rb.setup(left + '0' + H + R, len(left) + 1)
    return c
def learn_all(c):
    for Hh in HD:
        k = ("0", Hh)
        if k not in c.headers and k not in vis14.BAD:
            if not c.learn(k): vis14.BAD.add(k)
def snap(c):
    L = cells(c, c.lo, c.pos - 1)
    Rr = cells(c, c.pos + 11, c.hi + 1).rstrip('0')
    bits = []; k = 0
    while k + 1 < len(Rr) and Rr[k:k+2] in ('01', '11'): bits.append(Rr[k:k+2] == '01'); k += 2
    return L, bits, Rr[k:]
def isw(s): return len(s) % 3 == 0 and all(s[i:i+3] in ('000','100') for i in range(0, len(s), 3))
def run(flags, suf, p, X0, vbits, lim=10**6, maxsuf=6, ok=None):
    """p: digits low first.  -> (kind, info, events)"""
    E0 = enc(X0); left = E0 + enc(p[::-1]) + (suf if not suf.startswith('-') else ''); xend = len(E0)
    if suf.startswith('-'): left = left[:len(left) - int(suf[1:])]
    c = setup_c(left, HDR[flags], vbits); learn_all(c)
    lo0 = c.lo; base = c.lo  # absolute index of cell 0 of left is c.lo at start (=0)
    tab = c.tab; steps = 0; ev = []; touched = False
    while steps < lim:
        if c.state == ST and not c.get(c.pos - 1) and cells(c, c.pos, c.pos + 11) in HD:
            mt = c.match()
            if mt and mt[0] == 'tick' and mt[2][0] == '0':
                _, lc, key, VV, nb = mt
                w, u = lc[0], lc[1]; k = min((1 << w) - 1 - u, VV)
                if k > 0:
                    if lc[2] - 3 * w < base + xend: touched = True
                    ev.append(('ph', w, u, k)); c.jump(lc, key, VV, nb); steps += 1; continue
        i = c.pos + c.off
        if i < 1 or i >= len(c.c) - 1: c.grow(); i = c.pos + c.off
        tr = tab[2 * c.state + c.c[i]]
        if tr is None: return ('HALT', None, ev)
        c.c[i] = tr[0]; c.pos += tr[1]; c.state = tr[2]; steps += 1
        c.lo = min(c.lo, c.pos); c.hi = max(c.hi, c.pos)
        if c.state == ST and not c.get(c.pos - 1):
            Hh = cells(c, c.pos, c.pos + 11)
            if Hh in HD:
                fl = Hh[7] + Hh[9]
                if touched: return ('TOUCH', None, ev)
                L, bits, tail = snap(c)
                g = c.pos - 1 - base
                if g < xend:
                    cut = cells(c, base, c.pos + 1)
                    if g < xend - 2 or cut != E0[:g + 2] or cells(c, base, base + g) != E0[:g]: return ('TOUCH', None, ev)
                    if tail == '1': return ('R', (fl, '-%d' % (xend - g)), ev)
                    ev.append(('v', fl, 'cut')); continue
                lit = cells(c, base + xend, c.pos - 1)
                if cells(c, base, base + xend) != E0: return ('TOUCH', None, ev)
                # junction: lit = enc(Tp) + '10' + enc(A)
                for a in range(0, len(lit) // 3 + 1):
                    A = lit[len(lit) - 3 * a:] if a else ''; rest = lit[:len(lit) - 3 * a]
                    if rest.endswith('10') and isw(rest[:-2]) and isw(A) and tail == '1':
                        return ('J', (fl, rest[:-2], A), ev)
                if (ok is None and len(lit) <= maxsuf or ok is not None and lit in ok) and tail == '1':
                    return ('R', (fl, lit), ev)
                ev.append(('v', fl, lit[-12:]))
    return ('LIM', None, ev)
if __name__ == '__main__':
    flags, suf = sys.argv[1], sys.argv[2]
    rnd = random.Random(3)
    X0 = '1' + ''.join(rnd.choice('01') for _ in range(12)) + '1'
    for p in sys.argv[3:]:
        vb = [1, 0, 1, 1] + [rnd.randint(0, 1) for _ in range(30)] + [1]
        print(p, run(flags, suf, p, X0, vb))
