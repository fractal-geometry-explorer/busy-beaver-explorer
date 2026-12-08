"""Exact accelerated run of 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- (README, "Level rules").

The run-length simulator `rle.py` (runs of 110 and 001 crossed in one move, everything else cell by cell) is
stopped at every snapshot: the head in E on the blank cell right of the tape (one snapshot per round).  The
snapshot is written as items: runs t^n (t = 110), the defect D = 0 t^2 1 0 1 0, groups [t^x D]^m and single cells.
When the same skeleton (items with the numbers left out) is seen 4 times at equal spacing P rounds, with numbers
and step counts per period changing by constant amounts, the run jumps m periods at once, m chosen so that
every decreasing number stays at least 4 periods away from 0 (Quick_Sim style cycle jump; trusted, checked against
plain C simulation by validate.py).

usage: python3 levelsim.py MAXSTEPS [WALLSECONDS]
"""
import sys, time
from rle import *
DTOK = ['0', 2, '1', '0', '1', '0']

def parse(tk):
    """token list -> items: ('t',n) | ('D',) | ('c',ch); then group runs of [t^x D] repeated"""
    it = []; i = 0
    while i < len(tk):
        if tk[i:i+6] == DTOK: it.append(('D',)); i += 6
        elif isinstance(tk[i], int): it.append(('t', tk[i])); i += 1
        else: it.append(('c', tk[i])); i += 1
    # group units
    g = []; i = 0
    while i < len(it):
        if it[i][0] == 't' and i + 1 < len(it) and it[i+1] == ('D',):
            x = it[i][1]; j = i; m = 0
            while j + 1 < len(it) and it[j] == ('t', x) and it[j+1] == ('D',): j += 2; m += 1
            if m >= 2: g.append(('U', x, m)); i = j; continue
        g.append(it[i]); i += 1
    return g

def skel_vec(g):
    sk = []; v = []
    for x in g:
        if x[0] == 't': sk.append('t'); v.append(x[1])
        elif x[0] == 'U': sk.append('U'); v.extend([x[1], x[2]])
        else: sk.append(x[0] + (x[1] if x[0] == 'c' else ''))
    return tuple(sk), v

def rebuild(sk, v):
    tk = []; k = 0
    for s in sk:
        if s == 't':
            n = v[k]; k += 1
            if n > 0: tk.append(n)
        elif s == 'U':
            x, m = v[k], v[k+1]; k += 2
            for _ in range(m): tk.append(x); tk.extend(DTOK)
        elif s == 'D': tk.extend(DTOK)
        else: tk.append(s[1])
    return tk

def to_stack(tk):
    L = []
    for x in tk:
        if isinstance(x, int):
            if L and L[-1][0] == '110': L[-1][1] += x
            else: L.append(['110', x])
        else: L.append([x, 1])
    return L

def fmt(g):
    out = []
    for x in g:
        if x[0] == 't': out.append("t^%d" % x[1])
        elif x[0] == 'U': out.append("[t^%d D]x%d" % (x[1], x[2]))
        elif x[0] == 'D': out.append('D')
        else: out.append(x[1])
    return " ".join(out)

def run(maxsteps, maxrounds=None, report=None, log=None, wall=None, verbose=0):
    S = Sim(); rnd = 0; t0 = time.time(); nj = 0
    hist = {}   # skeleton -> list of (rnd, v, steps), last 4
    while not S.halted:
        S.step()
        if S.R or S.d != 1 or S.q != 4: continue
        rnd += 1
        while True:
            tk = tokens(S.L); g = parse(tk); sk, v = skel_vec(g)
            if report is not None and rnd in report: report[rnd] = (S.steps, tstr(tk))
            if log: log(rnd, S.steps, g)
            if S.steps >= maxsteps or (maxrounds and rnd >= maxrounds) or (wall and time.time()-t0 > wall):
                return S, rnd, nj
            H = hist.setdefault(sk, [])
            H.append((rnd, v, S.steps)); del H[:-4]
            if len(H) < 4: break
            P = H[3][0] - H[2][0]
            if H[2][0] - H[1][0] != P or H[1][0] - H[0][0] != P: break
            d1 = [a - b for a, b in zip(H[3][1], H[2][1])]
            if any(d1[i] != H[2][1][i] - H[1][1][i] or d1[i] != H[1][1][i] - H[0][1][i] for i in range(len(d1))): break
            if all(x == 0 for x in d1): break
            s1 = H[3][2]-H[2][2]; s2 = H[2][2]-H[1][2]; s3 = H[1][2]-H[0][2]
            if s1 - s2 != s2 - s3: break
            m = None
            for i, dd in enumerate(d1):
                if dd < 0:
                    mm = (v[i] - 4*(-dd) - 4) // (-dd)
                    m = mm if m is None else min(m, mm)
            if m is None or m < 2: break
            if report:
                nxt = [r for r in report if r > rnd and report[r] is None]
                if nxt: m = min(m, (min(nxt) - rnd) // P)
            if maxrounds: m = min(m, (maxrounds - rnd) // P)
            if m < 1: break
            D = s1 - s2
            v2 = [a + m*dd for a, dd in zip(v, d1)]
            S.steps += m*s1 + D*m*(m+1)//2
            S.L = to_stack(rebuild(sk, v2))
            rnd += m*P; nj += 1
            if verbose: print("jump P=%d m=%d rnd=%d steps=%.3e" % (P, m, rnd, S.steps), flush=True)
            hist[sk] = []   # restart history for this skeleton
            # loop again to log/report the new snapshot (no further jump from same sk immediately)
            tk = tokens(S.L); g = parse(tk); sk2, v = skel_vec(g)
            hist.setdefault(sk2, []).append((rnd, v, S.steps))
            if report is not None and rnd in report: report[rnd] = (S.steps, tstr(tk))
            if log: log(rnd, S.steps, g)
            break
    return S, rnd, nj

if __name__ == "__main__":
    import math
    S, r, nj = run(float(sys.argv[1]), wall=float(sys.argv[2]) if len(sys.argv) > 2 else None)
    print("steps 10^%.3f rounds %d jumps %d halted %s" % (math.log10(S.steps), r, nj, S.halted))
    s = fmt(parse(tokens(S.L)))
    print(len(s), s[:2000])
