"""The B-overflow transients of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC, epoch by epoch (7 December 2026).

The counter L left of the seam is cut out: every bounce into L is replaced by a reflector that sends the head back
to the seam in state A (A-mode) or E (E-mode).  L's own law (c/lonly.c, and lean/Dense.lean for its moves): from the
flip at width w, A-mode lasts exactly 3*2^w bounces and the following E-mode 3*2^w bounces (width w+1).

  python3 epochs.py check        # reproduce the 16 transients of the README; closed form and period 54 to w = 1200
  python3 epochs.py table N      # one line per width up to N: phase, t, v, clean-up (clean / travel), sends
  python3 epochs.py flip36       # the real machine (real L) from the w = 36 flip against the reflector model
"""
import sys
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s_, x in enumerate(TT):
    for b in range(2):
        y = x[3*b:3*b+3]
        T[(s_, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, ord(y[2])-65)
DIG = {'0': '0110', '1': '0010', '2': '1110', 'h': '0000'}
RD = {v: k for k, v in DIG.items()}
I0 = '0110110110110110110'               # the slot I (19 cells)
GF = '0110110011011001100110011011'      # G' at every E->A flip
G13 = '0110110011011011100110001011'     # G' when the first E-mode starts (w = 13, step 30,029,418)
T0 = '0011' * 4                          # t = 0

class Sim:
    """window (63 cells from the seam) and block (4-cell words), L replaced by a reflector"""
    def __init__(s, G, t, I, blk, m):
        s.tp = bytearray(int(c) for c in G + t + I)
        for d in list(blk) + ['0'] * (m - len(blk)):
            s.tp += bytearray(int(c) for c in DIG[d])
        s.tp += bytearray(64)
        s.sends = {'A': 0, 'E': 0, 'other': 0}
    def bounce(s, mode):
        pos = 0; st = 0 if mode == 'A' else 4; tp = s.tp
        while True:
            if pos >= len(tp) - 8: tp += bytearray(1024)
            tr = T[(st, tp[pos])]
            if tr is None: return 'HALT'
            w, mv, nx = tr; tp[pos] = w; q = pos + mv
            if pos == 62 and q == 63: s.sends['A' if nx == 0 else 'E' if nx == 4 else 'other'] += 1
            pos = q; st = nx
            if q == -1: return 'B' if nx == 1 else 'D' if nx == 3 else 'X' + chr(65 + nx)
    def nw(s):
        i = len(s.tp)
        while i > 63 and s.tp[i-1] == 0: i -= 1
        return (i - 63 + 3) // 4
    def win(s):
        x = ''.join(map(str, s.tp[:63])); return x[:28], x[28:44], x[44:]
    def blk(s):
        out = []; i = 63
        while i + 4 <= len(s.tp):
            out.append(RD.get(''.join(map(str, s.tp[i:i+4])), '?')); i += 4
        while out and out[-1] == 'h': out.pop()
        return ''.join(out)

def b3(v):
    s = ''
    while v: s += str(v % 3); v //= 3
    return s

_per = {}
def eperiod(G):
    """E-mode from window G' (t = 0): pre-period p and period (always 243 bounces, 32 A-sends per period)"""
    if G not in _per:
        s = Sim(G, T0, I0, '', 60); seen = {}; i = 0; a = []
        while True:
            k = s.win()[:2]
            if k in seen: break
            seen[k] = i; a.append(s.sends['A']); s.bounce('E'); i += 1
        p = seen[k]; assert i - p == 243 and s.sends['A'] - a[p] == 32
        _per[G] = p
    return _per[G], 243

def e_mode(G, w):
    """E-mode of width w (3*2^(w-1) bounces) from G', clean block: returns (t at the flip, block value v)"""
    p, per = eperiod(G); N = 3 * 2**(w-1)
    if N <= p + per: r, q = N, 0
    else: q = (N - p) // per; r = N - q * per
    s = Sim(G, T0, I0, '', 80)
    for _ in range(r): assert s.bounce('E') in ('B', 'D')
    assert s.win()[0] == GF
    return s.win()[1], s.sends['A'] + 32 * q

def a_window(t, w):
    """G' when the next E-mode starts: 3*2^w A-mode bounces from the flip (window is 81-periodic after ~600)"""
    r = 600 + (3 * 2**w - 600) % 81
    s = Sim(GF, t, I0, '', 80)
    for _ in range(r): s.bounce('A')
    return s.win()[0]

def cleanup(t, v, extra):
    """A-mode from the flip with block digits v and `extra` zero words behind them: (E-sends that are not visits,
    bounces to the first visit).  A travelling pattern shows as a count that grows with `extra`."""
    digs = b3(v); s = Sim(GF, t, I0, digs, len(digs) + extra); n0 = s.nw(); i = 0
    while s.nw() == n0:
        r = s.bounce('A'); i += 1
        assert r in ('B', 'D'), r
    return s.sends['E'] - (s.nw() - n0), i

def epochs(W):
    G = G13
    for w in range(13, W + 1):
        t, v = e_mode(G, w)
        yield w, G, t, v
        G = a_window(t, w)

README16 = '2122102 10220111 10221222 201202221 1121112201 2210002212 02110012021 010010211101 211020100012 1001112000211 00222211001001 00122200102002 002122102011011 001022011122022 2220121222121121 02022102220200201'.split()
LOOP16 = [204, 324, 204, 243, 162, 204, 324, 123, 324, 243, 243, 285, 366, 243, 204, 162]

def check():
    ok = True
    for (w, G, t, v), d, lp in zip(epochs(28), README16, LOOP16):
        c, b = cleanup(t, v, 40)
        good = b3(v).ljust(len(d), '0') == d and b == lp
        ok &= good
        print(w, 'digits', b3(v), 'README', d, 'clean-up bounces', b, lp, 'ok' if good else 'MISMATCH')
    seq = []; bad = 0
    for w, G, t, v in epochs(1200):
        seq.append((G, t))
        if v != 8 * ((2**(w+1) - 7) // 81): bad += 1
    per = all(seq[i] == seq[i+54] for i in range(len(seq) - 54))
    print('v = 8*floor((2^(w+1)-7)/81) for w = 13..1200:', bad == 0, '| (G\', t) periodic in w with period 54:', per)
    return ok and bad == 0 and per

def table(W):
    print('# w  w%54  G\'[12:]  t  clean-up  non-visit-E-sends  bounces-to-first-visit  v (base 3, lowest first; first 24)')
    for w, G, t, v in epochs(W):
        c1, b1 = cleanup(t, v, 40); c2, b2 = cleanup(t, v, 48)
        print(w, w % 54, G[12:], t, 'travel' if c2 != c1 else 'clean', c1, b1, b3(v)[:24], flush=True)

def flip36(B=6000, extra=60):
    """the real machine, L included, from the w = 36 flip (block shortened to len(v)+extra words), against Sim"""
    for w, G, t, v in epochs(36): pass
    digs = b3(v); M = len(digs) + extra
    Ls = '11' + '01' * (w - 1) + '0'                       # L at every E->A flip (odo.c prints it)
    left = ''.join(x + '01' for x in Ls)
    blk = ''.join(DIG[d] for d in digs) + DIG['0'] * (M - len(digs))
    off = 10000
    tp = bytearray(off) + bytearray(int(c) for c in left + GF + t + I0 + blk) + bytearray(100000)
    seam = off + len(left); pos = seam; st = 0; n = 0; b = 0
    while b < B:
        tr = T[(st, tp[pos])]
        if tr is None: print('HALT'); return False
        x, mv, nx = tr; tp[pos] = x; q = pos + mv
        if pos == seam - 1 and q == seam:
            b += 1
            assert nx == 0
        pos = q; st = nx; n += 1
    s = Sim(GF, t, I0, digs, M)
    for _ in range(B): s.bounce('A')
    real = ''.join(map(str, tp[seam:seam + 63 + 4*M + 400])).rstrip('0')
    model = ''.join(map(str, s.tp)).rstrip('0')
    print('w = 36 flip, %d bounces, %d steps of the real machine: window and block equal: %s' % (B, n, real == model))
    print('block end:', ' '.join(model[63+4*(M-6):][k:k+4] for k in range(0, 80, 4)))
    return real == model

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    if cmd == 'check': sys.exit(0 if check() else 1)
    elif cmd == 'table': table(int(sys.argv[2]))
    elif cmd == 'flip36': sys.exit(0 if flip36() else 1)
