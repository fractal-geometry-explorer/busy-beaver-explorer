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

def run(maxsteps, maxrounds=None, report=None, jump=True, log=None, wall=None):
    S = Sim(); rnd = 0; hist = []; t0 = time.time(); nj = 0
    while not S.halted:
        S.step()
        if S.R or S.d != 1 or S.q != 4: continue
        rnd += 1
        tk = tokens(S.L); g = parse(tk); sk, v = skel_vec(g)
        if report and rnd in report: report[rnd] = (S.steps, tstr(tk))
        if log: log(rnd, S.steps, g)
        if S.steps >= maxsteps or (maxrounds and rnd >= maxrounds) or (wall and time.time()-t0 > wall): break
        hist.append((rnd, sk, v, S.steps)); hist = hist[-20:]
        if not jump: continue
        for P in (2, 6, 1):
            if len(hist) < 3*P + 1: continue
            h = [hist[-1 - P*j] for j in range(4)]  # h[0] newest
            if any(x[1] != sk for x in h): continue
            d1 = [a - b for a, b in zip(h[0][2], h[1][2])]
            if any(d1[i] != h[1][2][i] - h[2][2][i] or d1[i] != h[2][2][i] - h[3][2][i] for i in range(len(d1))): continue
            if all(x == 0 for x in d1): continue
            s1 = h[0][3]-h[1][3]; s2 = h[1][3]-h[2][3]; s3 = h[2][3]-h[3][3]
            if s1 - s2 != s2 - s3: continue
            m = None
            for i, dd in enumerate(d1):
                if dd < 0:
                    mm = (v[i] - 4*(-dd) - 4) // (-dd)
                    m = mm if m is None else min(m, mm)
            if m is None or m < 4: continue
            if report:
                nxt = [r for r in report if r > rnd and report[r] is None]
                if nxt:
                    m = min(m, (min(nxt) - rnd) // P)
            if maxrounds: m = min(m, (maxrounds - rnd) // P)
            if m < 1: continue
            D = s1 - s2
            v2 = [a + m*dd for a, dd in zip(v, d1)]
            S.steps += m*s1 + D*m*(m+1)//2
            S.L = to_stack(rebuild(sk, v2))
            rnd += m*P; nj += 1
            hist = [(rnd, sk, v2, S.steps)]
            if report and rnd in report: report[rnd] = (S.steps, tstr(rebuild(sk, v2)))
            break
    return S, rnd, nj
if __name__ == "__main__":
    S, r, nj = run(float(sys.argv[1]), wall=float(sys.argv[2]) if len(sys.argv)>2 else None)
    print("steps %d rounds %d jumps %d halted %s" % (S.steps, r, nj, S.halted))
    print(fmt(parse(tokens(S.L)))[:3000])
