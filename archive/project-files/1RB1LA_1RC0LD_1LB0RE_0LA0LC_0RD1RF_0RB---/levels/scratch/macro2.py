import sys, time
from rle import *
from macro import parse, skel_vec, rebuild, to_stack, fmt, DTOK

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
