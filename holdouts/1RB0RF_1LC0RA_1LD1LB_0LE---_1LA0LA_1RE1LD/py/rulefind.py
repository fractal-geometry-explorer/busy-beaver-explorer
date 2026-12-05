"""How the block rules were found (rule-finding simulator, not needed to check anything): macro simulator for 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD.

Configuration at a round start:  0^inf W 1 B> 1 (01)^q 1^r 0^inf,  W a word of tokens
  ('O',1) = '1',  ('P',c) = (01)^c,  ('Z',c) = 0^c   (canonical: right-to-left greedy parse).
A transition is the run from one round start to the next (the head has been in the trailing ones in between).
Rules are inferred on small analogues of the same class (each count: exact below TH, else its residue mod 2),
as polynomials of degree <= 2 in the large counts, and checked on further random analogues."""
import sys, random, itertools
from fractions import Fraction
M = "1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD"
TR = {}
for i, s in enumerate(M.split('_')):
    for c in (0, 1):
        t = s[3*c:3*c+3]
        TR[(i, c)] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, 'ABCDEF'.index(t[2]))
B = 1
MOD = 2

def expand(tokens):
    out = []
    for t, c in tokens:
        out.append('1' if t == 'O' else ('01' * c if t == 'P' else '0' * c))
    return ''.join(out)

def parse(s):
    bl = []; i = len(s)
    while i > 0:
        j = i
        while j >= 2 and s[j-2:j] == '01': j -= 2
        if j < i: bl.append(('P', (i-j)//2)); i = j; continue
        j = i
        while j >= 1 and s[j-1] == '0': j -= 1
        if j < i: bl.append(('Z', i-j)); i = j; continue
        bl.append(('O', 1)); i -= 1
    return bl[::-1]

def canon(tokens):
    """Normal form of a token list (same as parse(expand(tokens)))."""
    out = []
    for t, c in tokens:
        if t != 'O' and c == 0: continue
        out.append([t, c])
        changed = True
        while changed and len(out) >= 2:
            changed = False
            a, b = out[-2], out[-1]
            if a[0] == b[0] and a[0] in 'PZ':
                a[1] += b[1]; out.pop(); changed = True
            elif a[0] == 'Z' and b[0] == 'O':
                out.pop(); a[1] -= 1
                if a[1] == 0: out.pop()
                out.append(['P', 1]); changed = True
            elif a[0] == 'Z' and b[0] == 'P' and False:
                pass
    # leading zeros are blank
    while out and out[0][0] == 'Z': out.pop(0)
    return [tuple(x) for x in out]

class Halt(Exception): pass

def run_concrete(tokens, q, r, maxn=10**7):
    """Run from the round start (tokens, q, r) to the next one. Returns (new_tokens_segment, wstart_index, q', r', steps, minpos)
    where minpos is the leftmost cell visited (index into the word string, may be negative)."""
    w = expand(tokens)
    cells = w + '11' + '01' * q + '1' * r
    off = 64
    tape = bytearray(off) + bytearray(int(ch) for ch in cells) + bytearray(64)
    pos = off + len(w) + 1; st = B; n = 0
    hi = off + len(cells) - 1
    lo = pos
    flag = False
    while n < maxn:
        if pos < 2:
            tape = bytearray(len(tape)) + tape; pos += len(tape)//2; off += len(tape)//2; hi += len(tape)//2; lo += len(tape)//2
        if pos >= len(tape) - 2:
            tape += bytearray(len(tape))
        c = tape[pos]
        if not flag:
            if pos > hi or all(tape[k] for k in range(pos, hi+1)): flag = True
        elif st == B and c == 1 and tape[pos-1] == 1:
            i = pos + 1; a = 0
            while i + 1 <= hi and tape[i] == 0 and tape[i+1] == 1: a += 1; i += 2
            b = 0
            while i <= hi and tape[i] == 1: b += 1; i += 1
            if i > hi:
                return tape, off, pos, a, b, n, lo
        t = TR[(st, c)]
        if t is None: raise Halt(n)
        tape[pos] = t[0]; pos += t[1]; st = t[2]; n += 1
        if pos > hi and tape[pos-1] and False: pass
        if t[0] and pos - t[1] > hi: hi = pos - t[1]
        while hi > 0 and tape[hi] == 0 and hi != pos: hi -= 1
        if pos < lo: lo = pos
    raise RuntimeError('maxn')

def transition_concrete(tokens, q, r):
    """Full next config by concrete simulation (small sizes). Returns (tokens', q', r', steps, ntouched)
    ntouched = number of trailing tokens whose cells were visited (len(tokens)+1 if the blank left of W was visited)."""
    tape, off, pos, a, b, n, lo = run_concrete(tokens, q, r)
    # token start offsets
    starts = []; x = off
    for t, c in tokens:
        starts.append(x); x += 1 if t == 'O' else (2*c if t == 'P' else c)
    if lo < off: k = len(tokens) + 1
    else:
        k = 0
        for i in range(len(tokens)-1, -1, -1):
            k += 1
            if starts[i] <= lo: break
        if not tokens: k = 0
    return tape, off, starts, pos, a, b, n, k

def segment_after(tokens, q, r, K):
    """Run concretely and return the result as (prefix_len, segment tokens, q', r', steps) with the window = last K tokens
    (K = len+1: whole tape)."""
    tape, off, starts, pos, a, b, n, k = transition_concrete(tokens, q, r)
    if k > K: return None
    if K > len(tokens):
        seg = ''.join(str(x) for x in tape[:pos-1]).lstrip('0')
        return 0, parse(seg), a, b, n
    st = starts[len(tokens)-K] if K > 0 else off + len(expand(tokens))
    seg = ''.join(str(x) for x in tape[st:pos-1])
    return len(tokens) - K, parse(seg), a, b, n

# ---------- classes and fitting ----------
def cls(c, TH):
    return ('e', c) if c < TH else ('b', (c - TH) % MOD)

def monomials(nv):
    ms = [()]
    ms += [(i,) for i in range(nv)]
    ms += [(i, j) for i in range(nv) for j in range(i, nv)]
    return ms

def evalpoly(coef, ms, xs):
    s = 0
    for c, m in zip(coef, ms):
        if c == 0: continue
        v = c
        for i in m: v *= xs[i]
        s += v
    return s

def solve(A, y):
    n = len(A[0]); A = [list(map(Fraction, row)) + [Fraction(v)] for row, v in zip(A, y)]
    rows = len(A); piv = []; ri = 0
    for col in range(n):
        p = None
        for i in range(ri, rows):
            if A[i][col] != 0: p = i; break
        if p is None: continue
        A[ri], A[p] = A[p], A[ri]
        pv = A[ri][col]; A[ri] = [v / pv for v in A[ri]]
        for i in range(rows):
            if i != ri and A[i][col] != 0:
                f = A[i][col]; A[i] = [a - f * b for a, b in zip(A[i], A[ri])]
        piv.append(col); ri += 1
        if ri == rows: break
    x = [Fraction(0)] * n
    for i, col in enumerate(piv): x[col] = A[i][n]
    # consistency
    for i in range(ri, rows):
        if A[i][n] != 0: return None
    return x

class Rule:
    pass

RULES = {}
STATS = {'infer': 0, 'concrete': 0}

def key_of(tokens, q, r, K, TH):
    win = tokens[len(tokens)-K:] if K <= len(tokens) else tokens
    return (K > len(tokens), tuple((t, cls(c, TH) if t != 'O' else None) for t, c in win), cls(q, TH), cls(r, TH), TH)

def instance(tokens, q, r, K, TH, rnd, spread):
    """Analogue of (tokens, q, r): window counts and q, r replaced by class representatives; prefix tokens kept small."""
    nt = len(tokens); w0 = nt - K if K <= nt else 0
    new = []; xs = []
    for i, (t, c) in enumerate(tokens):
        if i < w0:
            # prefix: shrink to a fixed small representative of its own class (never visited)
            new.append((t, c if c < 12 else 12 + c % 2) if t != 'O' else (t, 1)); continue
        if t == 'O' or c < TH: new.append((t, c)); continue
        v = TH + ((c - TH) % MOD) + MOD * rnd.randint(0, spread)
        new.append((t, v)); xs.append(v)
    qq = q if q < TH else TH + ((q - TH) % MOD) + MOD * rnd.randint(0, spread)
    rr = r if r < TH else TH + ((r - TH) % MOD) + MOD * rnd.randint(0, spread)
    if q >= TH: xs.append(qq)
    if r >= TH: xs.append(rr)
    return new, qq, rr, xs

def bigvars(tokens, q, r, K, TH):
    nt = len(tokens); w0 = nt - K if K <= nt else 0
    xs = [c for i, (t, c) in enumerate(tokens) if i >= w0 and t != 'O' and c >= TH]
    if q >= TH: xs.append(q)
    if r >= TH: xs.append(r)
    return xs

def infer(tokens, q, r):
    STATS['infer'] += 1
    for TH in (10, 16, 24):
        # find the window K on a representative analogue
        rnd = random.Random(12345)
        K = 1 if tokens else 0
        while True:
            tok2, q2, r2, xs = instance(tokens, q, r, K, TH, rnd, 2)
            try:
                tape, off, starts, pos, a, b, n, k = transition_concrete(tok2, q2, r2)
            except Halt as h:
                k = None
                return ('HALT', K, TH)  # crude: halting on the analogue
            if k <= K: break
            K = k
        key = key_of(tokens, q, r, K, TH)
        if key in RULES: return RULES[key]
        # sample
        nv = len(bigvars(tokens, q, r, K, TH))
        ms = monomials(nv)
        need = len(ms) + 4
        samples = []; struct = None; ok = True
        tries = 0
        while len(samples) < need + 6 and tries < 400:
            tries += 1
            tok2, q2, r2, xs = instance(tokens, q, r, K, TH, rnd, 6)
            try:
                res = segment_after(tok2, q2, r2, K)
            except Halt:
                ok = False; break
            if res is None: ok = False; break
            plen, seg, a, b, n = res
            s = tuple(t for t, c in seg)
            if struct is None: struct = s
            elif s != struct: ok = False; break
            samples.append((xs, [c for t, c in seg] + [a, b, n]))
        if not ok or not samples: continue
        nout = len(samples[0][1])
        A = [[evalpoly([1 if mm == m else 0 for mm in ms], ms, xs) for m in ms] for xs, _ in samples[:need]]
        coefs = []
        for o in range(nout):
            y = [out[o] for _, out in samples[:need]]
            cf = solve(A, y)
            if cf is None: ok = False; break
            coefs.append(cf)
        if not ok: continue
        # verify on the remaining samples
        for xs, out in samples[need:]:
            if [evalpoly(cf, ms, xs) for cf in coefs] != out: ok = False; break
        if not ok: continue
        rule = ('RULE', K, TH, struct, ms, coefs, key)
        RULES[key] = rule
        return rule
    raise RuntimeError('no rule for %r q=%r r=%r' % (tokens[-6:], q, r))

def apply(tokens, q, r):
    rule = infer(tokens, q, r)
    if rule[0] == 'HALT':
        raise Halt(rule)
    _, K, TH, struct, ms, coefs, key = rule
    xs = bigvars(tokens, q, r, K, TH)
    outs = [evalpoly(cf, ms, xs) for cf in coefs]
    for v in outs: assert v.denominator == 1
    outs = [int(v) for v in outs]
    seg = list(zip(struct, outs[:len(struct)]))
    q2, r2, n = outs[len(struct):]
    pre = tokens[:len(tokens)-K] if K <= len(tokens) else []
    return canon(pre + seg), q2, r2, n, rule

def accel(tokens, q, r, rule):
    """If the rule is a translation on its window that keeps the class, apply it t times at once. Returns None or result."""
    _, K, TH, struct, ms, coefs, key = rule
    if K > len(tokens): return None
    win = tokens[len(tokens)-K:]
    if tuple(t for t, c in win) != struct: return None
    xs = bigvars(tokens, q, r, K, TH)
    nv = len(xs)
    # translation: each output count = same input count + const; positions of big vars in window
    bigidx = [i for i, (t, c) in enumerate(win) if t != 'O' and c >= TH]
    deltas = []
    outs0 = [evalpoly(cf, ms, xs) for cf in coefs]
    # check linearity: coefs for token i must be x_i + d
    vi = 0; d = {}
    for i, (t, c) in enumerate(win):
        cf = coefs[i]
        if t == 'O' or c < TH:
            if outs0[i] != c: return None
            continue
        want_idx = bigidx.index(i)
        for j, m in enumerate(ms):
            exp = 1 if m == (want_idx,) else 0
            if j == 0: continue
            if cf[j] != exp: return None
        d[('t', i)] = cf[0]
    # q, r
    qi = len(bigidx); ri = qi + (1 if q >= TH else 0)
    for name, val, idx, cf in (('q', q, qi, coefs[len(struct)]), ('r', r, ri, coefs[len(struct)+1])):
        if val < TH:
            if evalpoly(cf, ms, xs) != val: return None
            continue
        for j, m in enumerate(ms):
            if j == 0: continue
            if cf[j] != (1 if m == (idx,) else 0): return None
        d[name] = cf[0]
    if not d: return None
    t = None
    vals = {('t', i): win[i][1] for i in bigidx}; vals['q'] = q; vals['r'] = r
    for k_, dv in d.items():
        if dv.denominator != 1 or dv % MOD != 0: return None
        if dv < 0:
            tt = (vals[k_] - TH) // (-dv)
            t = tt if t is None else min(t, tt)
    if t is None or t < 2: return None
    # steps: polynomial along j
    def at(j):
        xj = list(xs)
        k = 0
        for i in bigidx: xj[k] = xs[k] + d[('t', i)] * j; k += 1
        if q >= TH: xj[k] = q + d['q'] * j; k += 1
        if r >= TH: xj[k] = r + d['r'] * j
        return evalpoly(coefs[len(struct)+2], ms, xj)
    a0, a1, a2 = at(0), at(1), at(2)
    c2 = (a2 - 2*a1 + a0) / 2; b1 = a1 - a0 - c2; a = a0
    steps = a * t + b1 * t*(t-1)/2 + c2 * (t-1)*t*(2*t-1)/6
    assert steps.denominator == 1
    newwin = []
    for i, (tk, c) in enumerate(win):
        newwin.append((tk, int(c + d[('t', i)] * t)) if ('t', i) in d else (tk, c))
    q2 = q + d.get('q', 0) * t; r2 = r + d.get('r', 0) * t
    return canon(tokens[:len(tokens)-K] + newwin), int(q2), int(r2), int(steps), t

def deltas(tokens, q, r, rule):
    """If `rule` acts on its window as a translation (each big count + const, small counts and structure unchanged),
    return (K, TH, {var: delta}) with var ('t', i) for window index i, or 'q'/'r'; else None."""
    if rule[0] != 'RULE': return None
    _, K, TH, struct, ms, coefs, key = rule
    xs = bigvars(tokens, q, r, K, TH)
    if K > len(tokens): K = len(tokens)
    win = tokens[len(tokens)-K:]
    if tuple(t for t, c in win) != struct: return None
    bigidx = [i for i, (t, c) in enumerate(win) if t != 'O' and c >= TH]
    d = {}
    for i, (t, c) in enumerate(win):
        cf = coefs[i]
        if t == 'O' or c < TH:
            if evalpoly(cf, ms, xs) != c: return None
            continue
        want = bigidx.index(i)
        for j, m in enumerate(ms):
            if j and cf[j] != (1 if m == (want,) else 0): return None
        d[('t', i)] = cf[0]
    k = len(bigidx)
    for name, val, cf in (('q', q, coefs[len(struct)]), ('r', r, coefs[len(struct)+1])):
        if val < TH:
            if evalpoly(cf, ms, xs) != val: return None
            continue
        for j, m in enumerate(ms):
            if j and cf[j] != (1 if m == (k,) else 0): return None
        d[name] = cf[0]; k += 1
    if not d or any(v.denominator != 1 for v in d.values()): return None
    return K, TH, {a: int(b) for a, b in d.items()}

def shift(tokens, q, r, K, d, j):
    win = list(tokens[len(tokens)-K:]) if K else []
    for i in range(K):
        if ('t', i) in d: win[i] = (win[i][0], win[i][1] + d[('t', i)] * j)
    return list(tokens[:len(tokens)-K]) + win, q + d.get('q', 0) * j, r + d.get('r', 0) * j

def polysum(f, T):
    """sum_{j=0}^{T-1} f(j) for f a polynomial of degree <= 2 in j (checked on a 4th point)."""
    a0, a1, a2, a3 = f(0), f(1), f(2), f(3)
    assert a3 - 3*a2 + 3*a1 - a0 == 0, 'step count not quadratic along the run'
    c = Fraction(a2 - 2*a1 + a0, 2); b = a1 - a0 - c; a = a0
    s = a*T + b*Fraction(T*(T-1), 2) + c*Fraction((T-1)*T*(2*T-1), 6)
    assert s.denominator == 1
    return int(s)

def step_fast(tokens, q, r):
    """One macro step: a single rule, or a run of one rule (period 1) or of two alternating rules (period 2)
    that translate the same window. Returns (tokens, q, r, steps, rounds)."""
    nt, q1, r1, n1, R0 = apply(tokens, q, r)
    D0 = deltas(tokens, q, r, R0)
    if D0 is None: return nt, q1, r1, n1, 1
    K, TH, d = D0
    # period: 1 if all deltas even (class kept), else try 2
    def stepsof(tk, qq, rr):
        return apply(tk, qq, rr)[3]
    if all(v % MOD == 0 for v in d.values()):
        per = 1; dd = d
    else:
        D1 = deltas(nt, q1, r1, apply(nt, q1, r1)[4])
        if D1 is None or D1[0] != K or D1[2] != d: return nt, q1, r1, n1, 1
        per = 2; dd = {a: 2*b for a, b in d.items()}
    # how many periods keep every window count, q and r at or above TH (class is then unchanged)
    win = tokens[len(tokens)-K:] if K else []
    vals = {('t', i): win[i][1] for i in range(K) if ('t', i) in d}; vals['q'] = q; vals['r'] = r
    T = None
    for a, v in dd.items():
        if v < 0:
            # keep the counts of the period's intermediate configurations >= TH too
            lowest = vals[a] + (min(0, d[a]) if per == 2 else 0)
            tt = (lowest - TH) // (-v)
            T = tt if T is None else min(T, tt)
    if T is None or T < 2: return nt, q1, r1, n1, 1
    T -= 1
    f0 = lambda j: stepsof(*shift(tokens, q, r, K, dd, j))
    total = polysum(f0, T)
    if per == 2:
        f1 = lambda j: stepsof(*shift(nt, q1, r1, K, dd, j))
        total += polysum(f1, T)
    tk, qq, rr = shift(tokens, q, r, K, dd, T)
    return canon(tk), qq, rr, total, per * T

def counter_fast(tokens, q, r):
    """Closed-form runs of the proved rules x_round / x_restart (last token (01)^p) and z_round / z_restart
    (last token 0^a): returns (tokens, q, r, steps, rounds) or None if neither applies."""
    if not tokens: return None
    t, c = tokens[-1]
    steps = 0; rounds = 0
    if t == 'P':
        p = c
        while True:
            if p >= 2 and r >= 2:
                k = min(p // 2, r // 2)
                steps += k * (6*q + 18) + 9 * k * (k - 1); p -= 2*k; q += 3*k; r -= 2*k; rounds += k
            elif r == 0 and p >= 1:
                steps += 4*q + 12; p -= 1; q, r = 1, 2*q + 2; rounds += 1
            else: break
        if rounds == 0: return None
        return canon(tokens[:-1] + [('P', p)]), q, r, steps, rounds
    if t == 'Z':
        a = c
        while True:
            if a >= 3 and r >= 2:
                k = min((a - 1) // 2, r // 2)
                steps += k * (6*q + 10) + 6 * k * (k - 1); a -= 2*k; q += 2*k; r -= 2*k; rounds += k
            elif r == 0 and a >= 5:
                steps += 4*q + 11; a -= 5; q, r = 1, 2*q + 5; rounds += 1
            else: break
        if rounds == 0: return None
        return canon(tokens[:-1] + [('Z', a)]), q, r, steps, rounds
    return None

_step_fast_inferred = step_fast
def step_fast(tokens, q, r):
    res = counter_fast(tokens, q, r)
    if res is not None: return res
    return _step_fast_inferred(tokens, q, r)
