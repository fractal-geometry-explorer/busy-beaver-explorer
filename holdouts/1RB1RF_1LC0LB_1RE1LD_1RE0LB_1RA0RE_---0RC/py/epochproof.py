"""The epoch-level model of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC that the Lean proof follows (7 December 2026).

State per epoch: the window's G' at the start of E-mode, the number Z of block words in front of the end, and the
end (plain blank, or a k-word counter at a phase with m row words).  E-mode and A-mode counts come from the window
orbits (window_lean.collect), the clean-up from the T3 map (lean/Chain.lean: cnt, stp, fate), the travel of a
`2 1` (lean/Cleanup.lean: travel) and its arrival at the end (symbolic sends as in endc_lean.py), visits from the
counter's cycle.  Reproduces results/rlmodel-w13-2359.txt (zero run, counter words, row lengths) and runs to any
width in seconds.

  python3 py/epochproof.py W      # one line per width: Z, the end, travel and arrival with the margin
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from window_lean import collect, GF, I0, T0
from epochs import G13
from endc_lean import send, T as _T
class sim:
    @staticmethod
    def run(tape, st='E'):
        tape = list(tape) + [0] * 40; h = 0; s = 0; mx = 0
        while h >= 0:
            o = _T[st][tape[h]]
            assert o is not None
            tape[h], d, st = o[0], o[1], o[2]; h += d; s += 1; mx = max(mx, h)
            if h >= len(tape) - 5: tape += [0] * 40
        return st, s, ''.join(map(str, tape)).rstrip('0'), mx
ts, Gs, passes, graph = collect()
def orbit(W, mode):
    seen = {}; seq = []
    while (W, mode) not in seen:
        seen[(W, mode)] = len(seq); W2, s = graph[(W, mode)]; seq.append((W, ''.join(s))); W = W2
    return seq, seen[(W, mode)]
def mode_run(W, mode, N):
    """N bounces from window W: (sends string summary (A count, E count, order ok), final window)"""
    seq, p = orbit(W, mode); c = len(seq) - p
    def cnt(lo, hi):
        a = e = 0
        for i in range(lo, hi): s = seq[i][1]; a += s.count('A'); e += s.count('E')
        return a, e
    if N <= p: a, e = cnt(0, N); fin = seq[N][0] if N < len(seq) else graph[(seq[-1][0], mode)][0]
    else:
        q, r = divmod(N - p, c)
        a0, e0 = cnt(0, p); ac, ec = cnt(p, p + c); ar, er = cnt(p, p + r)
        a, e = a0 + q * ac + ar, e0 + q * ec + er
        fin = seq[p + r][0]
    return a, e, fin
ZW = '0110'
def cyc(s0):
    c = [s0]; x = s0; d = []
    while True:
        segs, z, x2, co, q = send(x, 0); assert z == 0; d.append(co)
        x = x2
        if x == s0: return c, d
        c.append(x)
CYC = {}
for k, s0 in ((3, '110001000101'), (4, '1100010011001101'), (5, '11000101110001011101')):
    CYC[k] = cyc(s0)
WHERE = {}
for k, (c, d) in CYC.items():
    for i, x in enumerate(c): WHERE[x] = (k, i)
def T3(u): return u // 3 + 4 if u % 3 == 2 else u // 3
def cleanup(u):
    cnt = stp = 0
    while u not in (0, 5):
        cnt += (0, 2, 1)[u % 3]; stp += 1; u = T3(u)
    return u, cnt, stp
def visits(end, n):
    if end[0] == 'plain': return end, n  # n zero words appended
    _, k, i, m = end; c, d = CYC[k]; L = len(c)
    q, r = divmod(n, L)
    m += q * sum(d) + sum(d[(i + j) % L] for j in range(r))
    return ('ctr', k, (i + n) % L, m), 0
def arrival(end):
    """the pair 2 1 right before the end; returns (sends, new end, zero words gained)"""
    if end[0] == 'ctr':
        _, k, i, m = end; x = '11100010' + CYC[k][0][i]; c = 5; z = 0; n = 0
        assert m >= 5
        while True:
            segs, zz, x, co, q = send(x, c); c = co; z += zz; n += 1
            if x in WHERE: kk, ii = WHERE[x]; return n, ('ctr', kk, ii, m - 5 + c), z, (k, i)
            assert n < 400, 'arrival does not settle'
    # plain end: concrete simulation on blank tape
    tape = '11100010'; n = 0
    while True:
        st, s, out, mx = sim.run([int(ch) for ch in tape]); assert st in 'BD'; n += 1; tape = out
        t = tape; z = 0
        while t.startswith(ZW): t = t[4:]; z += 1
        for x in WHERE:
            if t.startswith(x):
                rest = t[len(x):]; m = 0
                while rest.startswith('1001'): rest = rest[4:]; m += 1
                if rest == '1':
                    kk, ii = WHERE[x]; return n, ('ctr', kk, ii, m), z, ('plain',)
        assert n < 2000
def run(W):
    G = G13; Z = 2643; end = ('plain',); log = []
    for w in range(13, W + 1):
        # E-mode of width w: 3*2^(w-1) bounces from G, t = 0
        a, e, fin = mode_run(tuple(int(ch) for ch in G + T0 + I0), 'E', 3 * 2 ** (w - 1))
        end, app = visits(end, e); Z += app
        v = a; t = ''.join(map(str, fin[28:44])); assert ''.join(map(str, fin[:28])) == GF
        # A-mode of width w
        a0, E, fin = mode_run(tuple(int(ch) for ch in GF + t + I0), 'A', 3 * 2 ** w)
        u = v + a0; f, cn, sp = cleanup(u); used = cn; info = ''
        if f == 5:
            K = Z - sp - 2; ns, end2, z, frm = arrival(end); used += K + ns
            if used > E: log.append((w, 'MARGIN FAIL', E - used)); return log
            end = end2; Z += z - 2; info = 'travel %d + arrival %d from %s, margin %d' % (K, ns, frm, E - used)
        end, app = visits(end, E - used); Z += app
        G = ''.join(map(str, fin[:28])); assert ''.join(map(str, fin[28:44])) == T0
        log.append((w, Z, end, info)); print(w, Z, words(end), info, flush=True)
    return log
def words(end):
    if end[0]=='plain': return 'plain'
    _,k,i,m=end; x=CYC[k][0][i]; return ' '.join(x[j:j+4] for j in range(0,len(x),4))+' r^%d'%m
if __name__ == '__main__':
    run(int(sys.argv[1]))
