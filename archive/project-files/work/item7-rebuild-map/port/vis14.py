import sys
sys.path.insert(0, '/home/user/bbe/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
from rebuild import Rebuilder
M = "1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE"
rb = Rebuilder(M)
ST = "ABCDEF".index(rb.S)
HD = tuple("0110101%d1%d1" % (a, b) for a in (0, 1) for b in (0, 1))
BAD = set()
def cells(c, a, b): return "".join(str(c.get(i)) for i in range(a, b))
def trace(N, n, a=1, b=0, lim=10**7):
    left = rb.encode(N, "")
    H = "0110101%d1%d1" % (a, b)
    tape = left + "0" + H + "11" * n + "1"
    c = rb.setup(tape, len(left) + 1)
    tab = c.tab; steps = 0; out = []
    while steps < lim:
        mt = None
        if c.state == ST:
            lc = c.left_counter("0")
            if lc is not None:
                Hh = cells(c, c.pos, c.pos + 11)
                if Hh in HD and ("0", Hh) not in c.headers and ("0", Hh) not in BAD:
                    if not c.learn(("0", Hh)): BAD.add(("0", Hh))
                if ("0", Hh) in c.headers:
                    VV, nb = c.right_counter(c.pos + 11)
                    if nb: mt = ('tick', lc, ("0", Hh), VV, nb)
        if mt and mt[0] == 'tick':
            _, lc, key, VV, nb = mt
            f = rb.classify(c, lc, key, nb)
            if f is not None and steps > 0: out.append(('END', key[1])); return out
            w, u = lc[0], lc[1]; k = min((1 << w) - 1 - u, VV)
            if k > 0: out.append(('phase', w, u, k)); c.jump(lc, key, VV, nb); steps += 1; continue
        i = c.pos + c.off
        if i < 1 or i >= len(c.c) - 1: c.grow(); i = c.pos + c.off
        tr = tab[2 * c.state + c.c[i]]
        if tr is None: out.append(('HALT',)); return out
        c.c[i] = tr[0]; c.pos += tr[1]; c.state = tr[2]; steps += 1
        c.lo = min(c.lo, c.pos); c.hi = max(c.hi, c.pos)
        if c.state == ST:
            Hh = cells(c, c.pos, c.pos + 11)
            if Hh in HD and not c.get(c.pos - 1):
                L = cells(c, c.lo, c.pos - 1).lstrip('0'); R = cells(c, c.pos + 11, c.hi + 1).rstrip('0')
                bits = []; k = 0
                while k + 1 < len(R) and R[k:k+2] in ('01', '11'): bits.append(R[k:k+2] == '01'); k += 2
                V = sum(1 << q for q, bb in enumerate(bits) if bb); D = (1 << len(bits)) - V
                out.append((Hh[7] + Hh[9], L, len(bits), D, R[k:]))
    return out
if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    for s in sys.argv[3:]:
        N = int(s, 2); print(s)
        for x in trace(N, N.bit_length() + 2, a, b):
            print('  ', x if x[0] in ('phase', 'END', 'HALT') else (x[0], x[1][-24:], x[2], x[3], x[4][:8]))
