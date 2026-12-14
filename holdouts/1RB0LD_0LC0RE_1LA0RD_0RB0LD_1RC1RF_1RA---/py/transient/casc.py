"""The overflow of a whole chain, as lean/Ovf.lean's `casc` computes it, checked against the machine.

At an overflow the tape left of the engine is '1 0', a top run of k digits 1010, then Q0 rows: digits 1000/1010
(t0) and multipliers 110 (t1). `casc(rs, k)` (rows nearest the head first) is an exact port of Ovf.lean's `casc`:
it returns (m, outcome) where m is the number of Q0 calls the chain still takes normally and outcome says what the
next Q0 call does: ('brk', a, rows) a break script answering a (D, F or C) leaving the re-typed chain rows, or
('abs', rows) a normal call after which the break was absorbed. rows are nearest the head first, in front of the
far end '1010'. It returns None when one of Ovf.lean's checks fails (a list that does not fit, or no room).
Ovf.lean proves (kernel): whenever casc returns a result, the machine does what it says.

    python3 casc.py run FIRST LAST     # the run's overflows (PREOV = preov tape file, as sim.py)
    python3 casc.py random SEED N      # random chains: casc against the machine
    python3 casc.py room SEED N        # random chains with k >= 4 * (number of 110) + 2: casc never fails
"""
import os, sys, random, collections

here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import cascade_auto as ca

T = ca.T
ENC = {('t0', False): '1000', ('t0', True): '1010', ('t1', None): '110', ('t4', False): '000', ('t4', True): '010',
       ('t6', False): '0010', ('t6', True): '1010', ('t7', None): '1010', ('t16', False): '001', ('t16', True): '101',
       ('t18', None): '101', ('j', None): '110'}
TY = {'t0': (0, 0), 't1': (0, 0), 't4': (0, 2), 't6': (3, 3), 't7': (3, 2), 't16': (2, 3), 't18': (2, 2), 'j': (0, 2)}
DIG = {'t0', 't4', 't6', 't16'}

def carry(r, n):
    if r[0] in DIG: return (int(r[1]) + n) // 2
    if r[0] == 'j': return 0 if n == 0 else 2 + (n - 1) // 2
    return 3 * n

def upd(r, n):
    if r[0] in DIG: return (r[0], (int(r[1]) + n) % 2 == 1)
    if r[0] == 'j': return r if n == 0 else ('t4', (n - 1) % 2 == 1)
    return r

def pabsorb(rs, n):
    out = []
    for r in rs:
        out.append(upd(r, n)); n = carry(r, n)
    return out if n == 0 else None

def pwfb(rs): return all(TY[b[0]][0] == TY[a[0]][1] for a, b in zip(rs, rs[1:]))
def head_is(t, rs): return not rs or TY[rs[0][0]][0] == t

def ok_out(o):
    t = {('brk', 'D'): 3, ('brk', 'F'): 2, ('brk', 'C'): 2}.get(o[:2]) if o[0] == 'brk' else 0
    rows = o[2] if o[0] == 'brk' else o[1]
    return t is not None and pwfb(rows) and head_is(t, rows)

def cstep(x, m, o):
    j = m % 3
    if x[0] == 't0':
        m2 = 2 * m + 1 - int(x[1])
        if o[0] == 'abs': return m2, ('abs', [('t0', False)] + o[1])
        a, rows = o[1], o[2]
        if a == 'D': return m2, ('brk', 'D', [('t6', False)] + rows)
        r2 = pabsorb(rows, 2)
        return None if r2 is None else (m2, ('brk', 'D', [('t7', None)] + r2))
    if o[0] == 'abs':
        r2 = pabsorb(o[1], 2 - j)
        return None if r2 is None else (m // 3, ('abs', [('t1', None)] + r2))
    a, rows = o[1], o[2]
    if a == 'D':
        if j == 0:
            if rows and rows[0][0] == 't6': return m // 3, ('brk', 'D', [('t7', None), ('t16', rows[0][1])] + rows[1:])
            if rows and rows[0][0] == 't7': return m // 3, ('brk', 'D', [('t7', None), ('t18', None)] + rows[1:])
            return None
        return m // 3, ('brk', 'F' if j == 1 else 'C', [('t16', False)] + rows)
    if a == 'F' and j == 0: return m // 3, ('abs', [('j', None)] + rows)
    r2 = pabsorb(rows, 1 if j == 0 else 2)
    if r2 is None: return None
    if j < 2: return m // 3, ('abs', [('t4', False)] + r2)
    return m // 3, ('brk', 'C', [('t18', None)] + r2)

def casc(rs, k):
    res = (0, ('brk', 'D', [('t6', False)] * k))
    if not ok_out(res[1]): return None
    for x in reversed(rs):
        res = cstep(x, *res)
        if res is None or not ok_out(res[1]): return None
    return res

def cells(rows): return '1010' + ''.join(ENC[r] for r in reversed(rows))
def rows_of(o): return o[2] if o[0] == 'brk' else o[1]

def call(tape, p0, c):
    p = p0; s = c; n = 0
    while p <= p0:
        tr = T[(s, tape.get(p, 0))]
        if tr is None: return 'HALT'
        if tr[0]: tape[p] = 1
        else: tape.pop(p, None)
        p += tr[1]; s = tr[2]; n += 1
        if n > 10 ** 7: return 'LONG'
    return s

def q0_script(tape, p0):
    ex = [call(tape, p0, 'D')]
    if ex[0] == 'B':
        ex.append(call(tape, p0, 'C'))
        if ex[-1] == 'B': ex.append(call(tape, p0, 'C'))
    return ex, ex in (['B', 'E'], ['B', 'B', 'E'])

def check_chain(rs, k, mmax=5000):
    """casc against the machine on the chain itself (front cell at -1): returns (kind, ok)"""
    r = casc(rs, k)
    if r is None: return 'casc none', None
    m, o = r
    if m > mmax: return 'm too big', None
    w = '10' + '1010' * k + ''.join(ENC[x] for x in reversed(rs))
    n = len(w); tape = {i - n: 1 for i, ch in enumerate(w) if ch == '1'}
    for _ in range(m):
        ex, ok = q0_script(tape, -1)
        if not ok: return o[0], False
    ex, ok = q0_script(tape, -1)
    post = ''.join(str(tape.get(i, 0)) for i in range(min(tape), 0)).lstrip('0')
    good = (ok if o[0] == 'abs' else (not ok and ex[:-1] == ['B'] and ex[-1] == o[1])) and post == cells(rows_of(o)).lstrip('0')
    return o[0] + ('' if o[0] == 'abs' else ' ' + o[1]), good

def rand_rows(rng, n):
    return [rng.choice([('t0', False), ('t0', True), ('t1', None), ('t1', None)]) for _ in range(n)]

def run_mode(first, last):
    from sim import load
    from parse import wf_tokens, rparse
    def step(tape, p, s):
        tr = T[(s, tape.get(p, 0))]
        if tr[0]: tape[p] = 1
        else: tape.pop(p, None)
        return p + tr[1], tr[2]
    def find_start(li):   # as cascade_auto.py: the engine's call that carries off the far end
        tape, p, s, lo, hi = load(li); t = 0; p0 = p
        while True:
            c = tape.get(p, 0)
            if s == 'C' and abs(p - p0) < 150 and tape.get(p - 1, 0) == 1 and \
                    (c, tape.get(p + 1, 0), tape.get(p + 2, 0)) in ((0, 1, 0), (1, 1, 0), (0, 0, 0), (1, 0, 0)):
                r, _ = wf_tokens(tape, lo, p - 2, 0)
                rr, _i = rparse(tape, p + 3, max(tape) if tape else p)
                if r <= 4 and rr <= 1: return t
            p, s = step(tape, p, s); t += 1
            if p < lo: return None
    res = collections.Counter(); worst = None
    for li in range(first, last):
        t0 = find_start(li)
        if t0 is None: res['no engine start'] += 1; continue
        tape, p, s, lo, hi = load(li)
        for _ in range(t0): p, s = step(tape, p, s)
        b = p - 2
        pre = ''.join(str(tape.get(i, 0)) for i in range(lo, b + 1))
        words = []; i = 2
        while i < len(pre):
            for w in ('1000', '1010', '110'):
                if pre.startswith(w, i): words.append(w); i += len(w); break
            else: break
        if not pre.startswith('10') or i != len(pre): res['not 1 0 + Q0 rows'] += 1; continue
        k = 0
        while k < len(words) and words[k] == '1010': k += 1
        rs = [('t1', None) if w == '110' else ('t0', w == '1010') for w in words[k:]][::-1]
        nT = sum(1 for x in rs if x[0] == 't1')
        marg = k - (4 * nT + 2)
        r = casc(rs, k)
        if r is None: res['casc none'] += 1; continue
        m, o = r
        # the machine from the engine's call: the front's Q0 scripts at the boundary b | b+1
        cur = []; nn = 0; pend = None; t = 0; out = None
        while t < 3000000:
            np_, ns = step(tape, p, s); t += 1
            if p == b + 1 and np_ == b: pend = ns
            elif p == b and np_ == b + 1:
                cur.append(ns); p, s = np_, ns
                if cur in (['B', 'E'], ['B', 'B', 'E']):
                    if nn == m: out = ('abs',); break
                    nn += 1; cur = []
                elif cur not in (['B'], ['B', 'B']): out = ('brk', cur[-1]); break
                continue
            p, s = np_, ns
        if out is None: res['no outcome in 3e6 steps'] += 1; continue
        post = ''.join(str(tape.get(j, 0)) for j in range(min(tape), b + 1)).lstrip('0')
        want = ('abs',) if o[0] == 'abs' else ('brk', o[1])
        ok = nn == m and out == want and post == cells(rows_of(o)).lstrip('0')
        res['%s: casc result, m and tape %s' % (' '.join(want), 'match' if ok else 'DIFFER')] += 1
        res['k >= 4 * (number of 110) + 2' if marg >= 0 else 'k < 4 * (number of 110) + 2'] += 1
        if worst is None or marg < worst[0]: worst = (marg, li, k, nT)
    for x, v in sorted(res.items()): print('%6d  %s' % (v, x))
    print('smallest k - (4 * (number of 110) + 2): %d (overflow %d, k = %d, %d multipliers)' % worst)

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'run':
        run_mode(int(sys.argv[2]), int(sys.argv[3]))
    elif mode in ('random', 'room'):
        rng = random.Random(int(sys.argv[2])); res = collections.Counter()
        for _ in range(int(sys.argv[3])):
            rs = rand_rows(rng, rng.randint(0, 10))
            nT = sum(1 for x in rs if x[0] == 't1')
            k = rng.randint(4 * nT + 2, 4 * nT + 8) if mode == 'room' else rng.randint(0, 9)
            kind, ok = check_chain(rs, k)
            res[kind if ok is None else '%s: %s' % (kind, 'machine agrees' if ok else 'MACHINE DIFFERS')] += 1
        for x, v in sorted(res.items()): print('%6d  %s' % (v, x))
