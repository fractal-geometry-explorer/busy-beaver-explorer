"""Inner structure of one T81 visit (front a^n | W, head on the leading 0 in state E).

The visit first turns the front into a run of L = 2n+4 ones, then eats it 3 cells per round.
Each round rewrites the tape W to the right of the 1-run by a map R that depends on W only.
rounds(C) returns the (L, W) seen at each round; S_oracle(W) measures how many rounds W survives
using the C oracle: a^(3k+1) | W halts in one visit iff S(W) >= 2k+2.
"""
from t81 import M40, enc, merge, oracle

def parse(m):
    T = {}
    for i, tr in enumerate(m.split('_')):
        for b in (0, 1):
            s = tr[3*b:3*b+3]
            T[('ABCDEF'[i], b)] = None if s[0] == '-' else (int(s[0]), 1 if s[1] == 'R' else -1, s[2])
    return T
T40 = parse(M40)

def truetoks(bits):
    out = []; i = bits.find('1')
    while i != -1:
        j = bits.find('1', i+1)
        if j == -1: out.append('e'); break
        z = j-i-1; out.append({0: 'g0', 1: 'a', 2: '|', 3: 'x'}.get(z, f'g{z}')); i = j
    return out

def rle(ts):
    r = []
    for t in ts:
        if r and r[-1][0] == t: r[-1][1] += 1
        else: r.append([t, 1])
    return tuple((t, c) for t, c in r)

def rounds(C, maxs=10**8):
    tape = {i: int(ch) for i, ch in enumerate(enc(C))}
    pos = 0; st = 'E'; lo = 0; steps = 0; prevd = None; ev = []; minpos = 10**9
    while steps < maxs:
        b = tape.get(pos, 0); t = T40[(st, b)]
        if t is None: return 'HALT', ev
        w, d, ns = t
        if prevd == -1 and d == 1 and pos < minpos-1:
            minpos = pos
            full = ''.join(str(tape.get(i, 0)) for i in range(min(tape), max(tape)+1))
            L = len(full)-len(full.lstrip('1'))
            ev.append((L, rle(truetoks(full[L:]))))
        tape[pos] = w; prevd = d; pos += d; st = ns; steps += 1
        lo = min(lo, pos)
        if pos == lo and st == 'E': return 'RET', ev
    return 'MAX', ev

def S_oracle(W, cap=4000):
    """Lower bound on S(W) of the form 2k+2 (exact up to 1); returns 1 when S(W) < 2."""
    def halts(k):
        return oracle([merge([('a', 3*k+1), ('|', 1)] + list(W))], maxs=5e9)[0][1] is None
    if not halts(0): return 1
    lo, hi = 0, 1
    while hi < cap and halts(hi): lo, hi = hi, hi*2
    if hi >= cap: return None
    while hi-lo > 1:
        m = (lo+hi)//2
        if halts(m): lo = m
        else: hi = m
    return 2*lo+2
