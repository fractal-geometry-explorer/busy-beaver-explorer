import sys, random, collections; sys.path.insert(0,'/home/user/work/port')
import vis14
from cen14 import enc, isw, dec
HDR = {f: "0110101%s1%s1" % (f[0], f[1]) for f in ('00','01','10','11')}
def step(flags, suf, X, vbits, lim=10**6):
    """X: digits top first (top digit 1). Start: L = enc(X)+suf, gap, header, V. Run to the next clean visit
    (state D at a header, one 0 left), jumping proved tick phases? No: phases jumped only via vis14 logic, so we run
    raw but stop at the first visit."""
    left = enc(X) + suf
    R = ''.join('01' if v else '11' for v in vbits) + '1'
    c = vis14.rb.setup(left + '0' + HDR[flags] + R, len(left) + 1)
    tab = c.tab; steps = 0
    while steps < lim:
        i = c.pos + c.off
        if i < 1 or i >= len(c.c) - 1: c.grow(); i = c.pos + c.off
        tr = tab[2 * c.state + c.c[i]]
        if tr is None: return ('HALT', steps)
        c.c[i] = tr[0]; c.pos += tr[1]; c.state = tr[2]; steps += 1
        c.lo = min(c.lo, c.pos); c.hi = max(c.hi, c.pos)
        if c.state == vis14.ST:
            Hh = vis14.cells(c, c.pos, c.pos + 11)
            if Hh in vis14.HD and not c.get(c.pos - 1):
                L = vis14.cells(c, c.lo, c.pos - 1).lstrip('0'); Rr = vis14.cells(c, c.pos + 11, c.hi + 1).rstrip('0')
                bits = []; k = 0
                while k + 1 < len(Rr) and Rr[k:k+2] in ('01', '11'): bits.append(Rr[k:k+2] == '01'); k += 2
                return ('V', steps, Hh[7] + Hh[9], L, bits, Rr[k:])
    return None
def describe(X, L):
    E = enc(X); p = 0
    while p < len(L) and p < len(E) and L[p] == E[p]: p += 1
    for q in range(p, -1, -1):
        rest = L[q:]
        if q % 3 == 2 and q >= 2 and L[q-2:q] == '10' and isw(rest):
            return ('J', len(X) - (q + 1) // 3, dec(rest)[::-1])     # digits of X consumed (incl. junction 1), A low first
        if q % 3 == 0:
            for r in range(0, 7):
                body = rest[:len(rest) - r] if r else rest
                if isw(body): return ('R', len(X) - q // 3, rest[len(rest) - r:] if r else '', dec(body)[::-1])
    return ('?', L[-20:])
if __name__ == '__main__':
    flags, suf = sys.argv[1], sys.argv[2]
    for lowpat in sys.argv[3:]:
        X = '1001' + '0' * 6 + lowpat[::-1]          # lowpat given low first
        r = step(flags, suf, X, [1] * 3 + [0] * 30)   # V: plenty, odd
        if r[0] != 'V': print(lowpat, r); continue
        print(lowpat, '->', r[2], describe(X, r[3]), 'steps', r[1], 'Vlen', len(r[4]))
