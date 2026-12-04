"""xsim against a direct cell-by-cell run: the hash at exact step counts, for several block sizes."""
import random, sys
from xsim import Sim, parse
from cfghash import dense_hash

def direct(m, targets):
    T = parse(m); tape = {}; p = 0; q = 0; n = 0; out = {}
    for t in sorted(targets):
        while n < t:
            r = T[(q, tape.get(p, 0))]
            if r is None: return out
            tape[p], mv, q = r; p += mv; n += 1
        lo = min(list(tape) + [p]); hi = max(list(tape) + [p])
        left = [tape.get(i, 0) for i in range(p - 1, lo - 1, -1)]
        right = [tape.get(i, 0) for i in range(p, hi + 1)]
        out[t] = dense_hash(q, left, right)
    return out

MS = ["1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---", "1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA",
      "1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA", "1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA",
      "1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---", "1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---"]

if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    bad = 0; tot = 0
    for m in MS[int(sys.argv[2]):] if len(sys.argv) > 2 else MS:
        ts = sorted(set([0, 1, 2, 3] + [random.randrange(1, 3 * 10**6) for _ in range(40)]))
        ref = direct(m, ts)
        for K in (1, 2, 3, 4):
            s = Sim(m, K); got = {}
            s.run(120, ts, lambda t, h: got.__setitem__(int(t), h), max_n=4 * 10**6)
            for t in ts:
                tot += 1
                if got.get(t) != ref.get(t):
                    bad += 1; print("MISMATCH", m, K, t, got.get(t), ref.get(t))
            print(m, K, "jumps", s.njumps, "ok" if all(got.get(t) == ref.get(t) for t in ts) else "BAD", flush=True)
    print("total", tot, "bad", bad)
