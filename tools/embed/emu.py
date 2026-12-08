"""Finite block-simulation (emulation) check.
M emulates N via h(0)=0^k, h(1)=w (k bits, int w), state maps sig[(q,e)] -> M state,
e = 'L' (M head on the left edge cell of the block, arrived moving right) or 'R'.
For every reachable (q,e) and both symbols s with N(q,s) defined: run M inside block h(s)
from sig[(q,e)] until it leaves the block; it must leave on N's move side, having written h(N's symbol),
and the state at the first cell outside defines sig[(q', opposite)]. Returns (ok, sig, reason, steps_minmax)."""
def parse(m):
    T = {}
    for s, part in enumerate(m.split('_')):
        for r in range(2):
            c = part[3*r:3*r+3]
            T[(s, r)] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T

def mirror(T):
    return {k: (None if v is None else (v[0], -v[1], v[2])) for k, v in T.items()}

def bits(w, k):
    return [(w >> (k-1-i)) & 1 for i in range(k)]

def check(TM, TN, k, w, seed, maxin=10000):
    blk = {0: [0]*k, 1: bits(w, k)}
    sig = {seed[0]: seed[1]}
    todo = [seed[0]]
    done = set()
    lo, hi = 10**9, 0
    while todo:
        q, e = todo.pop()
        if (q, e) in done: continue
        done.add((q, e))
        m0 = sig[(q, e)]
        for s in (0, 1):
            tn = TN[(q, s)]
            if tn is None: continue
            ws, d, q2 = tn
            tape = blk[s][:]
            p = 0 if e == 'L' else k-1
            st = m0; n = 0
            while 0 <= p < k:
                tm = TM[(st, tape[p])]
                if tm is None: return False, sig, f'M halts inside block for N({q},{s})', None
                tape[p] = tm[0]; p += tm[1]; st = tm[2]; n += 1
                if n > maxin: return False, sig, 'loops in block', None
            side = 1 if p >= k else -1
            if side != d: return False, sig, f'exits wrong side N({"ABCDEF"[q]},{s})', None
            if tape != blk[ws]: return False, sig, f'writes wrong block N({"ABCDEF"[q]},{s})', None
            e2 = 'L' if d == 1 else 'R'
            key = (q2, e2)
            if key in sig and sig[key] != st: return False, sig, f'inconsistent state for {key}', None
            sig[key] = st
            lo, hi = min(lo, n), max(hi, n)
            todo.append(key)
    return True, sig, 'ok', (lo, hi)
