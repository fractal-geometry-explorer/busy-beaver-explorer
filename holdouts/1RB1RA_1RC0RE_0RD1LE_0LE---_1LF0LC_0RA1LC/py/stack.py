#!/usr/bin/env python3
"""Stack model of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC (bbchallenge 23160).

The rules are those of DeepMind's kernel-checked stack reduction
(google-deepmind/cryptids, BusyBeaver/BB6/Accelerations/StackReduction/
M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC.lean), written as list operations.

  L : runs left of the head, nearest first; entry a stands for 1^(a+1) 0  (enc1)
  M : cells right of the head, nearest first; entry u stands for 1^u 0     (encM), then 0^inf
  modes BR (B on the first cell of M), FL / EL (F / E on the last 1 of the nearest L run)

`python3 stack.py check N` replays N macro steps against the raw machine, cell for cell.
`python3 stack.py passes N` checks the one-pass map `pass_map` against the rules on N real passes
and on random words.
"""
import random, sys

def inc1(L):
    if not L: return [0]
    L[0] += 1; return L

def step(mode, L, M):
    """One macro step. Returns (mode, L, M); mode 'HALT-BR' / 'HALT-FL' on a halt."""
    def get(i):
        while len(M) <= i: M.append(0)
        return M[i]
    if mode == 'BR':
        t = get(0)
        if t >= 2: M[0] = t - 2; M.insert(0, 1); return 'FL', L, M          # step_BR_add_two
        if t == 1: u = get(1); del M[0:2]; L.insert(0, u + 1); return 'BR', L, M   # step_BR_one_cons
        if get(1) >= 1: del M[0]; return 'EL', inc1(L), M                     # step_BR_zero_succ
        if get(2) == 0: del M[0:3]; M.insert(0, 1); return 'FL', inc1(L), M  # step_BR_zero_zero_zero
        return 'HALT-BR', L, M                                                # step_BR_zero_zero_succ_halt
    c = M[0]; assert c >= 1, (mode, L[:5], M[:5])
    if mode == 'FL':
        if not L: del M[0]; return 'BR', [c], M                                # step_FL_nil
        a = L[0]
        if a == 0: return 'HALT-FL', L, M                                     # step_FL_zero
        if a == 1: del L[0]; M[0] = c + 3; return 'FL', L, M                  # step_FL_one
        L[0] = a - 2; M[0] = c + 2; return 'EL', L, M                         # step_FL_add_two
    if mode == 'EL':
        if not L: del M[0]; return 'BR', [c + 1], M                            # step_EL_nil
        a = L[0]
        if a == 0: del L[0]; M.insert(0, 1); return 'FL', L, M               # step_EL_zero
        if a == 1: del L[0]; M.insert(0, 2); return 'FL', L, M               # step_EL_one
        L[0] = a - 2; M.insert(0, 1); return 'EL', L, M                       # step_EL_add_two
    raise ValueError(mode)

INIT = ('EL', [1], [1, 3])   # reached from blank tape after 22 steps (init_reaches_stack_system)

def tape(mode, L, M):
    """Raw tape (string), head index, state letter."""
    left = ''.join('0' + '1' * (a + 1) for a in reversed(L))
    right = ''.join('1' * u + '0' for u in M)
    s = left + right
    if mode == 'BR': return s, len(left), 'B'
    if not L: return '0' + s, 0, mode[0]
    return s, len(left) - 1, mode[0]

# ---- one pass: BR at the left end with L = [c], to the next such moment ----------------------------
def fl_block(a):
    """Entries FL pushes for a run entry a >= 2, nearest first (before the +2 of its left neighbour)."""
    return [1] * (a // 2) if a % 2 == 0 else [2] + [1] * ((a - 3) // 2)

def pass_map(c, M):
    """(c, M) -> (c', M') or 'HALT-BR'. M without trailing zeros. Left to right, one element of delay."""
    M = list(M)
    def get(i): return M[i] if i < len(M) else 0
    a = [c]; i = 0
    while get(i) == 1:                        # BR crosses pairs (1, u), pushing u + 1
        a.append(get(i + 1) + 1); i += 2
    t = get(i)
    if t >= 2: case, T, rest = 'A', [1, t - 2], M[i + 1:]
    elif get(i + 1) >= 1: case, cB, rest = 'B', get(i + 1), M[i + 2:]; a[-1] += 1
    elif get(i + 2) == 0: case, T, rest = 'C', [1], M[i + 3:]; a[-1] += 1
    else: return 'HALT-BR'
    out = []; pending = 0
    for j, x in enumerate(a):
        if case == 'B' and j == len(a) - 1:      # EL on the incremented last element, M top cB untouched
            b = fl_block(x + 2); b[0] += pending; out += b + [cB]; break
        if x == 1: pending += 3; continue        # FL over a run of 2: top + 3, nothing pushed
        b = fl_block(x); b[0] += pending; out += b; pending = 2
    if case != 'B': T = list(T); T[0] += pending; out += T
    out += rest
    while out and out[-1] == 0: out.pop()
    return out[0], out[1:]

def pass_ref(c, M):
    mode, L, MM = 'BR', [c], list(M)
    while True:
        pm = mode; mode, L, MM = step(mode, L, MM)
        if mode.startswith('HALT'): return mode
        if mode == 'BR' and pm in ('FL', 'EL'):
            while MM and MM[-1] == 0: MM.pop()
            assert len(L) == 1
            return L[0], MM

# ---- checks -----------------------------------------------------------------------------------------
TM = '1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC'

def check_raw(N):
    from collections import defaultdict
    tm = {}
    for i, r in enumerate(TM.split('_')):
        for b in range(2):
            x = r[3 * b:3 * b + 3]
            tm[('ABCDEF'[i], b)] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, x[2])
    tp = defaultdict(int); p = 0; s = 'A'; steps = 0
    def norm():
        ks = [k for k, v in tp.items() if v]; lo = min(ks + [p]); hi = max(ks + [p])
        return ''.join(str(tp[i]) for i in range(lo, hi + 1)), p - lo
    def strip(st, h):
        i = 0
        while i < len(st) and st[i] == '0' and i < h: i += 1
        st = st[i:]; h -= i; j = len(st)
        while j > h + 1 and st[j - 1] == '0': j -= 1
        return st[:j], h
    mode, L, M = INIT[0], list(INIT[1]), list(INIT[2])
    for n in range(N):
        ts, th, tq = tape(mode, L, M); ts += '0' * max(0, th + 1 - len(ts)); want = strip(ts, th) + (tq,)
        k = 0
        while strip(*norm()) + (s,) != want:
            b = tp[p]; a = tm[(s, b)]; tp[p] = a[0]; p += a[1]; s = a[2]; steps += 1; k += 1
            assert k < 10 ** 6, ('mismatch at macro step', n)
        mode, L, M = step(mode, L, M)
        assert not mode.startswith('HALT')
    print('raw machine agrees with the stack model for', N, 'macro steps (', steps, 'machine steps)')

def check_passes(N):
    mode, L, M = INIT[0], list(INIT[1]), list(INIT[2]); cnt = 0
    while cnt < N:
        pm = mode; mode, L, M = step(mode, L, M)
        if mode == 'BR' and pm in ('FL', 'EL'):
            MM = list(M)
            while MM and MM[-1] == 0: MM.pop()
            assert pass_ref(L[0], MM) == pass_map(L[0], MM); cnt += 1
    rnd = random.Random(1)
    for _ in range(200000):
        c = rnd.randint(1, 6); M = [rnd.choice([0, 1, 1, 1, 2, 3, 4, 5]) for _ in range(rnd.randint(0, 12))]
        while M and M[-1] == 0: M.pop()
        assert pass_ref(c, M) == pass_map(c, M), (c, M)
    print('pass_map agrees with the rules on', N, 'real passes and 200,000 random words')

if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'check'
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    if what == 'check': check_raw(n)
    else: check_passes(n)
