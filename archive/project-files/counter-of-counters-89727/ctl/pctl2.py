"""pctl with several periods: state = (window K, per period P in PS: (a0, gaps...))."""
import sys
from pctl import *
import pctl
class Abs2:
    def __init__(s, K, R, C, M, PS=(2,3)): s.K,s.R,s.C,s.M,s.PS = K,R,C,M,PS
    inc = pctl.Abs.inc
    def blank(s): return ((H,)*s.K,)+tuple((INF,)+(INF,)*(s.R-1) for _ in s.PS)
    def prepend(s, q, x):
        win = q[0]
        nw = canon((x,)+win[:s.K-1])
        if nw == (H,)*s.K: return s.blank()
        out=[nw]
        for P, st in zip(s.PS, q[1:]):
            a0, gaps = st[0], st[1:]
            o = 0 if (s.K < P or win[P-1] == H) else win[P-1]
            if x == o: out.append((s.inc(a0) if a0 != INF else INF,)+gaps)
            else: out.append((0, s.inc(a0) if a0 != INF else INF)+gaps[:s.R-2])
        return tuple(out)
if __name__=='__main__':
    K,R,C,Mo = map(int, sys.argv[1:5]); PS=tuple(map(int, sys.argv[5].split(','))) if len(sys.argv)>5 else (2,3)
    res, why = search('1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA', Abs2(K,R,C,Mo,PS), maxS=1_500_000)
    print(why)
