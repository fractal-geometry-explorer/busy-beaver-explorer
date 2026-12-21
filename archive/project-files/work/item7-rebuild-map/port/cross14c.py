import sys, random; sys.path.insert(0,'/home/user/work/port')
import fx14
from vis14 import cells, HD, ST
from cen14 import enc
def canon(L, Torig):
    """L = enc(T') + junk + A ; A greedy aligned from the right; T' maximal prefix of enc(Torig) aligned"""
    a = 0
    while 3 * (a + 1) <= len(L) and L[len(L) - 3 * a - 3:len(L) - 3 * a] in ('000', '100'): a += 1
    # do not let A run into the leading zeros beyond the sentinel: fine
    A = L[len(L) - 3 * a:] if a else ''; rest = L[:len(L) - 3 * a]
    E = enc(Torig); t = 0
    while 3 * (t + 1) <= len(rest) and rest[3 * t:3 * t + 3] == E[3 * t:3 * t + 3]: t += 1
    return len(Torig) - t, rest[3 * t:], ''.join('1' if A[i] == '1' else '0' for i in range(0, len(A), 3))
def run(flags, junk, w, T, vbits, lim=10**6, stop_any=False):
    left = enc(T) + junk + '100' * w
    c = fx14.setup_c(left, fx14.HDR[flags], vbits); fx14.learn_all(c)
    base = c.lo; tab = c.tab; steps = 0; first = True; vis = []
    while steps < lim:
        if c.state == ST and not c.get(c.pos - 1) and cells(c, c.pos, c.pos + 11) in HD:
            if not first:
                mt = c.match(); fl = cells(c, c.pos, c.pos + 11); fl = fl[7] + fl[9]
                L = cells(c, base, c.pos - 1)
                cn = canon(L, T)
                k = min((1 << len(cn[2])) - 1 - int(cn[2] or '0', 2), mt[3]) if mt and mt[0] == 'tick' and mt[2][0] == '0' else -1
                vis.append((fl,) + cn + (k,))
                if stop_any or k > 0 or (cn[2] and set(cn[2]) == {'1'}) or len(vis) > 30: return vis
            first = False
        i = c.pos + c.off
        if i < 1 or i >= len(c.c) - 1: c.grow(); i = c.pos + c.off
        tr = tab[2 * c.state + c.c[i]]
        if tr is None: return vis + ['HALT']
        c.c[i] = tr[0]; c.pos += tr[1]; c.state = tr[2]; steps += 1
        c.lo = min(c.lo, c.pos); c.hi = max(c.hi, c.pos)
    return vis + ['LIM']
if __name__ == '__main__':
    flags, junk, w = sys.argv[1], sys.argv[2], int(sys.argv[3])
    rnd = random.Random(1)
    for p in sys.argv[4:]:
        T = '1' + ''.join(rnd.choice('01') for _ in range(6)) + '1' + p
        vb = [1, 0, 1] + [rnd.randint(0, 1) for _ in range(30)] + [1]
        r = run(flags, junk, w, T, vb)
        print(f"{p:>8} {flags} {junk:>2} w{w}:", ' | '.join(f"{x[0]} d{x[1]} [{x[2]}] {x[3]} k{x[4]}" if isinstance(x, tuple) else x for x in r))
