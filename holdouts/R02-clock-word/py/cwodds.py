"""Halting odds for the clock-and-word machines from the phase map (cwmodel.Model).

A halt can only happen in a plain run (the ticks and their P-steps are proved halt-free), and the plain runs that
read more than a few cells are the ones after a failed tick (stack events).  So the model is: at a stack event the
low part of the stack (the binary digits of R) and the word are 'random'.  We take the real stack events of the
orbit, replace R by a random R' (variant 'full': uniform below 2^K; variant 'low': the low B bits of R re-drawn),
keep the word, and follow the map until the next stack event (the cascade after a stack is a run of short 'zeros'
steps), a halt, or a step limit.  The halt fraction is the hazard per stack event.

Also counts, on the real orbit, the near misses: plain-run steps in the halting state (reading the other symbol).

usage: python3 cwodds.py MACHINE EVENTS TRIALS [low B | full] [seed]
"""
import sys
import random
import cwmodel

def halting_tr(T):
    return [k for k, v in T.items() if v is None]

def follow(M, o, maxsteps=400):
    """From a model outcome, run the map until the next stack event's plain run is done; 'halt'/'fail'/'ok'/'long'."""
    for _ in range(maxsteps):
        if o[0] == "halt":
            return "halt"
        if o[0] != "ts":
            return "fail"
        _, l, j, w, _ = o
        kind, info, o = M.next(l, j, w)
        if kind == "stack":
            return "halt" if o[0] == "halt" else "ok"
    return "long"

def main():
    m = sys.argv[1]
    E = int(sys.argv[2]); trials = int(sys.argv[3])
    var = sys.argv[4] if len(sys.argv) > 4 else "low"
    B = int(sys.argv[5]) if var in ("low", "word") else 0
    seed = int(sys.argv[-1]) if len(sys.argv) > 6 else 1
    rng = random.Random(seed)
    M = cwmodel.Model(m)
    hq = halting_tr(M.T)
    o = M.start()
    ev = 0
    res = {}
    n = 0
    while o[0] == "ts" and ev < E:
        _, l, j, w, _ = o
        kind, info, o2 = M.next(l, j, w)
        if kind == "stack":
            ev += 1
            K, R, t = info["K"], info["R"], info["ticks"]
            # recover the word after the R P-steps (as in next)
            # rebuild: replay ticks to get W, then cur
            W = bytes(w)
            for tt in range(t):
                W = M.Pk(j + tt, W)[0]
            cur = W
            for i in range(K - 1, -1, -1):
                r = M.Pk(i, cur)
                if r is not None:
                    cur = r[0]
            rest = list(l[M.g * (t + 1):])
            for _ in range(trials):
                if var == "full":
                    R2 = rng.randrange(2 ** K)
                else:
                    bb = min(B, K)
                    R2 = (R >> bb << bb) | rng.randrange(2 ** bb)
                cw = list(cur)
                if var == "word":
                    R2 = R
                    cw = cw + [0] * max(0, B - len(cw))
                    for q in range(B):
                        cw[q] = rng.randrange(2)
                ll = M.PL + M.stk(K, R2) + rest
                oo = M.xrun(ll, M.PR + cw, M.Z)
                r = follow(M, oo, 40) if oo[0] != "halt" else "halt"
                res[r] = res.get(r, 0) + 1
                n += 1
        o = o2
    print(m, var, B, "events", ev, "trials", n, res, "hazard", res.get("halt", 0) / max(n, 1), "halt-tr", hq)

if __name__ == "__main__":
    main()
