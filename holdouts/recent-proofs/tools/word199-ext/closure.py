"""Randomized closure test of a window-k (k-testable) language R of words, for 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE.
Idea: the clock only counts P-steps, so an invariant needs (1) R closed under a normal P-step and (2) for W in R on
which P is abnormal, the phase end with ANY stack (pairs from {00,10}) and any level j gives a new phase start
1^1 0 W' with W' in R, without halting.  R is learned from real words (tick visits and P-iterates), then random words of R
are pushed through P and through the phase end.
usage: closure.py K LOG10 NRANDOM [seed]"""
import os, sys, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, Clock
M = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
K = int(sys.argv[1]); LOG = int(sys.argv[2]); NR = int(sys.argv[3]); random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1); ROUNDS = int(sys.argv[6]) if len(sys.argv) > 6 else 10; MINW = int(sys.argv[5]) if len(sys.argv) > 5 else 20
c = Clock(M); T = c.T
A, B, C, D, E, F = range(6)

def pstep(W, budget=10 ** 6):
    """one P-step on W alone: ('ok', W') / ('abn', None) / ('loop', None)"""
    plc, prc = bytes(c.plc), bytes(c.prc)
    G = 8
    tp = bytearray(G) + bytearray(plc) + bytearray(prc) + bytearray(W) + bytearray(64)
    p = G + len(plc); st = c.Z; off = G + len(plc) + len(prc)
    j0 = bytes(c.jcells(c.B0))
    for n in range(budget):
        tr = T[(st, tp[p])]
        if tr is None: return ('halt', None)
        tp[p], d, st = tr; p += d
        if p >= len(tp) - 2: tp += bytearray(len(tp))
        if p <= G:
            if p < G: return ('abn', None)
            if st == c.Y and tp[G] == c.h:
                if bytes(tp[G:G + len(j0)]) != j0: return ('abn', None)
                return ('ok', bytes(tp[G + len(j0):]).rstrip(b'\0'))
    return ('loop', None)

def phase_end(stack, j, W, budget=10 ** 7):
    """run from  stack 0 0 F>1^(3+2j) 0 W  to the next visit E>0 1^L 0 W' at the left end"""
    left = bytes(stack) + b'\0\0'
    blk = bytes([1] * (3 + 2 * j)) + b'\0'
    P0 = 20000
    tp = bytearray(P0) + bytearray(left) + bytearray(blk) + bytearray(W) + bytearray(P0)
    p = P0 + len(left); st = F; lo = p
    for n in range(budget):
        if st == E and tp[p] == 0 and p <= lo and p <= P0:
            L = 0
            while tp[p + 1 + L] == 1: L += 1
            return ('visit', L, bytes(tp[p + L + 2:]).rstrip(b'\0'))
        tr = T[(st, tp[p])]
        if tr is None: return ('halt', n, None)
        tp[p], d, st = tr; p += d; lo = min(lo, p)
    return ('loop', None, None)

# ---- samples
samples = []
h = Hybrid(M)
for t, L, W in h.visits(10 ** LOG):
    if t == 'HALT': break
    if len(W) >= MINW: samples.append(W)
extra = []
for W in samples[::3]:
    cur = W
    for i in range(40):
        r = pstep(cur)
        if r[0] != 'ok': break
        cur = r[1]; extra.append(cur)
samples += extra
print(len(samples), 'sample words')

TOK = True
def toks(W):
    return tuple(len(x) for x in bytes(W).decode('latin1').replace('\x01','1').replace('\x00','0').split('0'))
def untok(t):
    return bytes(int(ch) for ch in '0'.join('1' * n for n in t))
def pad(W): return (-1,) * (K - 1) + toks(W) + (-2,) * (K - 1)
grams = set()
for W in samples:
    x = pad(W)
    for i in range(len(x) - K + 1): grams.add(x[i:i + K])
print('K =', K, 'windows:', len(grams))
def inR(W):
    x = pad(W)
    return all(x[i:i + K] in grams for i in range(len(x) - K + 1))
print('all samples in R:', all(inR(W) for W in samples))
succ = {}
for gm in grams: succ.setdefault(gm[:-1], []).append(gm[-1])

def rand_word(minlen):
    cur = (-1,) * (K - 1); out = []
    while True:
        ch = succ.get(cur[-(K - 1):])
        if not ch: return None
        if len(out) >= minlen and -2 in ch: b = -2
        else:
            opts = [x for x in ch if x != -2] or ch
            b = random.choice(opts)
        if b == -2:
            # finish with end markers
            tail = cur[-(K - 1):]
            ok = True
            for i in range(K - 1):
                tail = tail + (-2,)
                if tail[-K:] not in grams: ok = False; break
            if ok:
                w = untok(out).rstrip(b'\0')
                return w
            # dead: retry
            return None
        out.append(b); cur = cur + (b,)
        if len(out) > 3000: return None

# W_M samples: end of the P-orbit of real phase-start words, and their phase ends with the real-ish stack
def orbit_end(W):
    cur = bytes(W); k = 0
    while c.Q(k, cur)[0] != 'abn': k += 1
    for j in range(k, -1, -1):
        r = c.Q(j, cur)
        if r[0] != 'abn': cur = (r[0] + cur[r[1]:]).rstrip(b'\0')
    return cur
starts = []
prevL = None
h2 = Hybrid(M)
for t, L, W in h2.visits(10 ** LOG):
    if t == 'HALT': break
    if L == 1 and len(W) >= MINW: starts.append(W)
for W in starts:
    WM = orbit_end(W)
    for x in (WM,):
        xx = pad(x)
        for i in range(len(xx) - K + 1): grams.add(xx[i:i + K])
print('added', len(starts), 'orbit ends; windows', len(grams))
def addw(W):
    x = pad(W); n = 0
    for i in range(len(x) - K + 1):
        g = x[i:i + K]
        if g not in grams:
            grams.add(g); succ.setdefault(g[:-1], []).append(g[-1]); n += 1
    return n
succ.clear()
for gm in grams: succ.setdefault(gm[:-1], []).append(gm[-1])
s = lambda x: ''.join(map(str, x))
for rnd in range(ROUNDS):
    st = dict(P=0, Pnew=0, abn=0, endnew=0, halt=0, longL=0, fail=0, other=0)
    newtot = 0
    for i in range(NR):
        W = rand_word(random.choice([15, 30, 60, 100]))
        if W is None: st['fail'] += 1; continue
        r = pstep(W)
        if r[0] == 'ok':
            st['P'] += 1; n = addw(r[1]); newtot += n; st['Pnew'] += n > 0
        elif r[0] == 'abn':
            st['abn'] += 1
            npairs = random.randint(2, 40)
            stack = bytes([1, 0, 0, 0]) + b''.join(random.choice([b'\x00\x00', b'\x01\x00']) for _ in range(npairs))
            j = random.randint(0, 4)
            e = phase_end(stack, j, W)
            if e[0] == 'halt':
                st['halt'] += 1
                if st['halt'] <= 2: print('   HALT: W =', s(W)[:200], 'stack', s(stack), 'j', j)
            elif e[0] == 'visit' and e[1] == 1:
                n = addw(e[2]); newtot += n; st['endnew'] += n > 0
            else: st['longL'] += 1
        else: st['other'] += 1
    print('round', rnd, st, 'new windows', newtot, 'total', len(grams), flush=True)
