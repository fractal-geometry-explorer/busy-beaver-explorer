#!/usr/bin/env python3
"""RLE simulator with two accelerations:
 1. uniform run crossing (state q reading s writes w, moves d, stays q),
 2. counter jumps via busycoq's count_maxQ (Section Gen, does not use `exhaust`):
    RecT l0 tp (Q++ws) d0 (0^(2k) r) -->* RecT (l0 1^N) tp (Q ++ D2^L) D1 r
    when tp in {TDig D2, TLone}, Q has no D3, Inv ws d0, d0 != Dm,
    3(wv(ws d0)+k) = 2*4^(L+1)-5, N = cls(ws d0) + 2k - cls(D2^L D1).
Usage: acc.py TM maxmacro [report_every]
Prints a line at every RecT config whose digit count differs from the last one printed.
"""
import sys, os
ALLOW_D1=int(os.environ.get('D1','1'))

TM = sys.argv[1]
MAXM = int(sys.argv[2])
rows = TM.split('_')
T = {}
for q, row in enumerate(rows):
    for b in range(2):
        x = row[3*b:3*b+3]
        T[(q, b)] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)

# digits: Dm=-1, D0..D3 = 0..3 ; Rl d as (a,b): 1^a 0 1^b 0 read outward from head
AB = {(3, 2): -1, (2, 2): 0, (3, 3): 1, (2, 3): 2, (3, 4): 3}
RL = {v: k for k, v in AB.items()}
CL = {-1: 7, 0: 6, 1: 8, 2: 7, 3: 9}
NAME = {-1: 'm', 0: '0', 1: '1', 2: '2', 3: '3'}

# tape: L, R lists of [sym, count], top (nearest head) at end. Empty stack = blank forever.
L = []
R = []
h = 0
s = 0
steps = 0   # base steps simulated directly (jumps not counted)
jumps = 0


def push(st, sym, n):
    if n <= 0:
        return
    if st and st[-1][0] == sym:
        st[-1][1] += n
    else:
        st.append([sym, n])


def pop1(st):
    if not st:
        return 0
    top = st[-1]
    sym = top[0]
    top[1] -= 1
    if top[1] == 0:
        st.pop()
    return sym


def ok_scan(word):  # ok false word
    st = False
    for d in word:
        if d == 2:
            continue
        if d == 3:
            if st:
                st = False
            else:
                return False
        else:
            st = True
    return True


def wv(word):
    v = 0
    for d in word:
        v = 4 * v + d
    return v


def parse_rect():
    """Return (digits_top_first, d0, tp, depth_in_L) or None. digits list = Q++ws (top first), d0 lowest."""
    # outward runs of L
    i = len(L) - 1
    if i < 0 or L[i] != [1, 1]:
        return None
    i -= 1
    if i < 0 or L[i] != [0, 1]:
        return None
    i -= 1
    ones = []
    while True:
        if i < 0 or L[i][0] != 1:
            return None
        ones.append(L[i][1])
        i -= 1
        if i < 0 or L[i][0] != 0:
            return None
        z = L[i][1]
        if z >= 2:
            break
        i -= 1
        if len(ones) > 20000:
            return None
    # L[i] is the 0-run (>=2) after base; i index of it
    if len(ones) % 2 == 1:
        if ones[-1] != 3:
            return None
        tp = 'L'
        body = ones[:-1]
    else:
        if (ones[-2], ones[-1]) == (2, 3):
            tp = 'D2'
        elif (ones[-2], ones[-1]) == (3, 3) and ALLOW_D1:
            tp = 'D1'
        else:
            return None
        body = ones[:-2]
    dig = []
    for j in range(0, len(body), 2):
        ab = (body[j], body[j + 1])
        if ab not in AB:
            return None
        dig.append(AB[ab])
    if not dig:
        return None
    d0 = dig[0]
    word = dig[1:][::-1]  # Q++ws, top first
    return word, d0, tp, i


def try_jump():
    global h, jumps
    p = parse_rect()
    if p is None:
        return False
    word, d0, tp, zi = p
    if d0 == -1:
        return False
    # zeros available from head
    if h != 0:
        return False
    if not R:
        z = None
    else:
        z = 1 + (R[-1][1] if R[-1][0] == 0 else 0)
        if len(R) == 1 and R[-1][0] == 0:
            z = None
    n = len(word)
    best = None
    for Lw in range(n, -1, -1):
        Q = word[:n - Lw]
        ws = word[n - Lw:]
        if 3 in Q:
            continue
        lowc = 3 if d0 in (2, 3) else d0
        if not ok_scan(ws + [lowc]):
            continue
        num = 2 * 4 ** (Lw + 1) - 5
        k = num // 3 - wv(ws + [d0])
        if k <= 0:
            continue
        if z is not None and 2 * k > z:
            continue
        best = (Lw, Q, ws, k)
        break
    if best is None:
        return False
    Lw, Q, ws, k = best
    N = sum(CL[d] for d in ws + [d0]) + 2 * k - (7 * Lw + 8)
    assert N >= 0
    # rebuild L: keep L[:zi] (l0 below), 0-run of zi minus 2 belongs to l0
    zl = L[zi][1] - 2
    del L[zi:]
    push(L, 0, zl)
    push(L, 1, N)
    push(L, 0, 2)
    if tp == 'L':
        push(L, 1, 3)
    elif tp == 'D2':
        push(L, 1, 3); push(L, 0, 1); push(L, 1, 2)
    else:
        push(L, 1, 3); push(L, 0, 1); push(L, 1, 3)
    for d in Q + [2] * Lw + [1]:
        a, b = RL[d]
        push(L, 0, 1); push(L, 1, b); push(L, 0, 1); push(L, 1, a)
    push(L, 0, 1); push(L, 1, 1)
    # consume 2k zeros starting at head
    rem = 2 * k - 1  # head cell is the first
    if R:
        if R[-1][0] == 0:
            R[-1][1] -= rem
            if R[-1][1] == 0:
                R.pop()
        else:
            assert rem == 0
    h = pop1(R)
    jumps += 1
    return True


def wall_info():
    p = parse_rect()
    if p is None:
        return None
    word, d0, tp, zi = p
    # wall = 1-run below base zero-run
    wall = L[zi - 1][1] if zi >= 1 and L[zi - 1][0] == 1 else 0
    debris = sum(c for _, c in L[:zi - 1]) if zi >= 1 else 0
    deb = L[:zi - 1]
    return word, d0, tp, L[zi][1], wall, deb


lastn = -1
macro = 0
while macro < MAXM:
    macro += 1
    if s == 2 and h == 0:
        if try_jump():
            w = wall_info()
            if w:
                word, d0, tp, z0, wall, deb = w
                n = len(word) + 1
                if n != lastn:
                    lastn = n
                    ds = ''.join(NAME[d] for d in [d0] + word[::-1])
                    debs = ' '.join(f'{sym}^{cnt}' for sym, cnt in (deb if tp=='D2' else deb[-12:]))
                    print(f'macro {macro} jumps {jumps} n={n} tp={tp} z0={z0} wall={wall} digits(head-out)={ds} debris_runs={len(deb)} top: {debs}', flush=True)
            continue
    t = T[(s, h)]
    if t is None:
        print('HALT', macro, steps)
        break
    w, d, nq = t
    if nq == s:
        # uniform crossing: head cell and the run of h in direction d
        src, dst = (R, L) if d == 1 else (L, R)
        cnt = 1
        if src and src[-1][0] == h:
            cnt += src[-1][1]
            src.pop()
        elif not src and h == 0:
            print('runaway to blank', macro); break
        push(dst, w, cnt)
        steps += cnt
        h = pop1(src)
        continue
    if d == 1:
        push(L, w, 1); h = pop1(R)
    else:
        push(R, w, 1); h = pop1(L)
    s = nq
    steps += 1
print('end macro', macro, 'jumps', jumps, 'direct steps', steps)
