"""tick_blackbox.py: usage  python3 tick_blackbox.py XFROM XTO [SHOW]
Top-level tick from a visit [P, x, 1, 2] with the word P as a black box (README, "Towards a proof for x >= 4").
The black box is entered on its last cell in state A, C or D and gives the head back as in the outcome table measured
by lemt2.c.  Everything right of P is simulated cell by cell.  Explore all choices; report halts and the visits."""
import sys
from collections import deque
M = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"
TR = {(q, y): (int(M[q*7+y*3]), 1 if M[q*7+y*3+1] == 'R' else -1, ord(M[q*7+y*3+2]) - 65) for q in range(6) for y in range(2) if M[q*7+y*3+2] != '-'}
A, B, C, D, E, F = range(6)
REFINE = True
# outcomes: entry state -> list of (exit state, second-last cell, last cell)
OUT = {A: [(B, 0, 1), (B, 1, 1), (C, 1, 1), (D, 1, 0), (E, 0, 1)],
       C: [(A, 1, 0), (F, 1, 1)],
       D: [(A, 1, 0), (A, 1, 1), (B, 0, 1), (B, 1, 1), (C, 1, 1), (D, 1, 0), (F, 1, 1)]}
def explore(x, maxstates=2000000, verbose=False):
    # after the visit: P's last cell under A, context = 1 0 1 0 1^(x-2) 0 1 0 1 0
    ctx0 = (1, 0, 1, 0) + (1,) * (x - 2) + (0, 1, 0, 1, 0)
    start = ('enter', A, (1, 1), ctx0)        # entering P in A; P's last two cells unknown: take (1,1) and (0,1)
    seen = set(); Q = deque([('enter', A, (0, 1), ctx0, 'G'), ('enter', A, (1, 1), ctx0, 'G')]); res = {'halt': [], 'visits': set(), 'states': 0}; par = {}; res['par'] = par
    while Q:
        st, pa = Q.popleft() if isinstance(Q[0], tuple) and len(Q[0]) == 2 and isinstance(Q[0][0], tuple) else (Q.popleft(), None)
        if st in seen: continue
        par[st] = pa
        seen.add(st)
        if len(seen) > maxstates: res['limit'] = True; break
        kind, s, (c2, c1), ctx, ty = st
        if kind == 'enter':            # head on P's last cell (c1) in state s
            if c1 == 1:
                outs = [(A, 1, 0)] if (ty == 'W' and s == C and REFINE) else OUT[s]
                for (e, a2, a1) in outs: Q.append((('arrive', e, (a2, a1), ctx, 'G'), st))
            else:                      # last cell 0 (then c2 = 1)
                if s == A: Q.append((('arrive', B, (c2, 1), ctx, 'G'), st))
                elif s == C: Q.append((('enter', D, (1, 1), ctx, 'G'), st))     # C fills the cell, D stands on the cell before: same as D on the last cell
                elif s == D: Q.append((('arrive', E, (c2, 1), ctx, 'G'), st))
            continue
        # arrive: head on ctx[0] in state s; simulate inside the context
        t = list(ctx); h = 0; q = s; ty2 = 'W' if s == E else 'G'
        for n in range(200000):
            if h < 0: Q.append((('enter', q, (c2, c1), tuple(t), ty2), st)); break
            if h >= len(t): t.append(0)
            y = t[h]
            hi = max((i for i, v in enumerate(t) if v), default=-1)
            if q == C and y == 0 and h > hi:      # a visit
                res['visits'].add(((c2, c1), tuple(t[:hi + 1]))); break
            if (q, y) not in TR: res['halt'].append((st, tuple(t), h)); break
            w, d, q = TR[q, y]; t[h] = w; h += d
        else: res.setdefault('loop', []).append(st)
    res['states'] = len(seen); return res
def blocks(cells):
    out = []; run = 0
    for v in cells:
        if v: run += 1
        else: out.append(run); run = 0
    out.append(run); return out
if __name__ == '__main__':
    for x in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        r = explore(x)
        vis = sorted(set((lc, tuple(blocks(c))) for lc, c in r['visits']))
        print(f"x={x}: states {r['states']}, halts {len(r['halt'])}, loops {len(r.get('loop', []))}, visits {len(vis)}" + (' LIMIT' if r.get('limit') else ''))
        if r['halt']:
            st, t, h = r['halt'][0]; print('   first halt from', st[0], 'ABCDEF'[st[1]], st[2], ''.join(map(str, st[3])), '->', ''.join(map(str, t)), 'head', h)
        if len(sys.argv) > 3:
            for lc, b in vis[:int(sys.argv[3])]: print('   visit: P ends', lc, 'then blocks', b)
