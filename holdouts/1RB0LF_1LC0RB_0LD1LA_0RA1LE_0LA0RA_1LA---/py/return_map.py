#!/usr/bin/env python3
"""The first-return map of 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA--- on round starts with the short tail.

In the run from blank tape the tail of the round start keeps coming back to the short tail `0 (01)^13`:
346 of the first 2,000 round starts are  A> 1 (01)^4 1 (01)^N 0 (01)^13  (A on the leftmost 1).  Such a tape is one
integer N, so the run is the orbit of N under the first-return map G: N -> the N of the next round start with
the short tail.  This script computes G(N) for a range of N with the replay of fast_rounds.py (same shift rules
and the same jump heuristic, so the same level of trust), and reports for each N: the next N, the number of
rounds in between, or HALT, or no return within the limit of rounds.

usage: return_map.py LO HI [MAXROUNDS=300]     prints  N  rounds  G(N) | HALT | OPEN
       return_map.py orbit COUNT               the orbit of the blank run under G (first return is N = 14)
"""
import sys

_a = sys.argv[1:]
sys.argv = [sys.argv[0], "0"]
sys.set_int_max_str_digits(0)
import fast_rounds as fr  # noqa: E402
from fast_rounds import Config, itersym, symtm  # noqa: E402

SHORT = "0 (01)^13"
LAST = {}          # step counts of the last excursion: at its return, and at each of its round starts


def excursion(N, max_rounds=300):
    """(rounds, next N) or (rounds, 'HALT') or (max_rounds, 'OPEN'), from the round start N with the short tail."""
    c = Config.parse(f"0^inf A> 1 (01)^4 1 (01)^{N} 0 (01)^13 0^inf")
    hist = []; rounds = 0; LAST["round_steps"] = []
    try:
        while rounds < max_rounds:
            first = [True]

            def stop(x):
                if first[0]:
                    first[0] = False; return False
                return fr.at_left(x)
            fr.run2(c, stop)
            c = itersym.nf(c)
            sig = itersym.shape(c); es = [e.k for e in itersym.exps(c)]; st = c.steps.k
            hist.append((sig, es, st)); hist = hist[-5:]
            s = fr.show(c)
            if s.startswith("1 (01)^4 1 (01)^"):
                rounds += 1
                LAST.setdefault("round_steps", []).append(st)
                t = s.split()
                if " ".join(t[4:]) == SHORT:
                    LAST["steps"] = st
                    return rounds, int(t[3][5:])
            if len(hist) == 5 and all(h[0] == sig for h in hist):
                d = [[b - a for a, b in zip(hist[i][1], hist[i + 1][1])] for i in range(4)]
                ds = [hist[i + 1][2] - hist[i][2] for i in range(4)]
                if d[0] == d[1] == d[2] == d[3] and ds[1] - ds[0] == ds[2] - ds[1] == ds[3] - ds[2]:
                    dd = d[0]; q = ds[1] - ds[0]
                    ks = [(e - fr.MARGIN) // -x for e, x in zip(es, dd) if x < 0]
                    K = min(ks) if ks else 0
                    if K >= 2:
                        c = itersym.with_exps(c, [e + K * x for e, x in zip(es, dd)])
                        c.steps = symtm.lin(st + K * ds[3] + q * K * (K + 1) // 2)
                        hist = []
    except symtm.Halted:
        return rounds, "HALT"
    return rounds, "OPEN"


if __name__ == "__main__":
    if _a[0] == "orbit":
        N = 14
        for i in range(int(_a[1])):
            r, N2 = excursion(N, 2000)
            print(N if len(str(N)) < 40 else f"({len(str(N))} digits)", r, flush=True)
            if not isinstance(N2, int):
                print(N2); break
            N = N2
    else:
        lo, hi = int(_a[0]), int(_a[1]); mr = int(_a[2]) if len(_a) > 2 else 300
        for N in range(lo, hi):
            r, N2 = excursion(N, mr)
            print(N, r, N2, flush=True)
