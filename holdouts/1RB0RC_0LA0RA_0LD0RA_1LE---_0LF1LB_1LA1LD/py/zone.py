"""Left-zone explorer for 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD and its mirrored sibling
1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC (see README, "The left zone and the 303 copy bits").

State: the exact cells from the left end to the last irregular cell (a defect off the bulk lattice, a junction, an
odd cell) plus 6 cells, and the bulk's lattice phase.  The bulk is replaced by a generated lattice that makes the
sweep reach the zone in copy mode (input 1) or cycle mode (input 0); that bit is the only coupling (Bulk.lean).
A step runs the real machine to the next D-turn.

  python3 zone.py check [MACHINE]          replay the real run to 2e7 steps; every real step must be a successor
  python3 zone.py bfs R [MACHINE]          all zone states reachable from D-turn 200 when at most R copy bits come
                                           in a row; prints the count and whether a halt is reachable
MACHINE: main (default) or sibling.  R = 302 closes with 115,252 states and no halt (about 5 min); R = 303 reaches a
halt.
"""
import sys, collections

MAIN = '1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD'
SIB_MIRROR = '1LB1LD_1RC0RC_0LD0RB_1LF0RE_0LD---_0LA1LC'   # 1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC, left <-> right

LMIN, MARG, PB = 12, 6, 30

def table(M):
    tr = {}
    for q, g in enumerate(M.split('_')):
        for y in (0, 1):
            t = g[3 * y:3 * y + 3]
            tr[(q, y)] = None if t[2] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tr

def bulk(P, mode):
    b = ['10'] * P; b[P - 1] = '00'
    if mode: b[P - 3] = '00'
    return ''.join(b)

def split(cells):
    N = len(cells); off = N % 2; P = (N - off) // 2; last = -1
    for j in range(P):
        st = off + 2 * j; pr = cells[st:st + 2]; idx = P - 1 - j
        if pr == '10' or (pr == '00' and (idx == 0 or idx % 3 == 2)): continue
        last = st + 1
    if off and last < 0: last = 0
    if cells[-2:] != '00': return ('BADEND',)
    c = max(LMIN, last + 1 + MARG)
    if (N - c) % 2: c += 1
    if N - c < 6: return ('SHORT',)
    return (cells[:c], ((N - c) // 2) % 3)

def dturn(T, hi, ph, h, q, s):
    return ph == hi and h < ph and q == 3 and T[hi] == 0 and T[hi - 1] == 0 and s > 2

def step(tr, Z, phi, mode, maxsteps=10 ** 7):
    P = PB + ((phi - PB) % 3)
    tape = list(map(int, Z + bulk(P, mode)))
    h = len(tape) - 2; q = 3; lo = 0; hi = len(tape) - 1
    T = collections.defaultdict(int, enumerate(tape))
    for s in range(maxsteps):
        t = tr[(q, T[h])]
        if t is None: return ('HALT',)
        w, d, nq = t; T[h] = w; ph = h; h += d; q = nq
        if h < lo: lo = h
        if h > hi: hi = h
        elif dturn(T, hi, ph, h, q, s):
            return split(''.join(str(T[i]) for i in range(lo, hi + 1)))
    return ('LONG',)

def real_dturns(tr, nsteps):
    T = collections.defaultdict(int); h = lo = hi = 0; q = 0; out = []
    for s in range(nsteps):
        t = tr[(q, T[h])]
        if t is None: break
        w, d, nq = t; T[h] = w; ph = h; h += d; q = nq
        if h < lo: lo = h
        if h > hi: hi = h
        elif ph == hi and h < ph and q == 3 and T[hi] == 0 and T[hi - 1] == 0:
            out.append(''.join(str(T[i]) for i in range(lo, hi + 1)))
    return out

def main():
    cmd = sys.argv[1]
    which = sys.argv[-1] if sys.argv[-1] in ('main', 'sibling') else 'main'
    tr = table(MAIN if which == 'main' else SIB_MIRROR)
    if cmd == 'check':
        rows = real_dturns(tr, 2 * 10 ** 7); ok = bad = 0
        for a, b in zip(rows, rows[1:]):
            a, b = split(a), split(b)
            if len(a) < 2 or len(b) < 2: continue
            if b in (step(tr, a[0], a[1], 0), step(tr, a[0], a[1], 1)): ok += 1
            else: bad += 1
        print('real steps matched', ok, 'missed', bad)
    elif cmd == 'bfs':
        R = int(sys.argv[2])
        rows = real_dturns(tr, 2 * 10 ** 6)
        start = split(rows[200]) + (0,)
        seen = {start}; Q = collections.deque([start]); halts = 0
        while Q:
            s = Q.popleft()
            for m in (0, 1):
                run = s[2] + 1 if m else 0
                if run > R: continue
                r = step(tr, s[0], s[1], m)
                if len(r) < 2:
                    if r[0] == 'HALT': halts += 1
                    else: raise SystemExit('abstraction failed: %s' % (r,))
                    continue
                r = r + (run,)
                if r not in seen: seen.add(r); Q.append(r)
        print('R', R, 'states', len(seen), 'halts reachable' if halts else 'no halt',
              'largest zone', max(len(x[0]) for x in seen), 'cells')

if __name__ == '__main__':
    main()
