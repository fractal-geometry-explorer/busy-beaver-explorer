"""Word fronts at the stack events of the real orbit, against the fronts that would halt.

For the first EVENTS stack events: the first B cells of the word left after the failed tick (cur).  Then, for the
real stack and every one of the 2^B fronts (rest of the word kept), whether the plain run and its cascade halt.
Prints the distinct real fronts with counts, and how many of the 2^B fronts halt at each event.

usage: python3 cwfronts.py MACHINE EVENTS B
"""
import sys
import cwmodel
from cwodds import follow

def main():
    m, E, B = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    M = cwmodel.Model(m)
    o = M.start()
    ev = 0
    real = {}
    danger = {}
    while o[0] == "ts" and ev < E:
        _, l, j, w, _ = o
        kind, info, o2 = M.next(l, j, w)
        if kind == "stack":
            ev += 1
            K, R, t = info["K"], info["R"], info["ticks"]
            W = bytes(w)
            for tt in range(t):
                W = M.Pk(j + tt, W)[0]
            cur = W
            for i in range(K - 1, -1, -1):
                r = M.Pk(i, cur)
                if r is not None:
                    cur = r[0]
            cw = list(cur) + [0] * max(0, B - len(cur))
            f = "".join(map(str, cw[:B]))
            real[f] = real.get(f, 0) + 1
            rest = list(l[M.g * (t + 1):])
            ll = M.PL + M.stk(K, R) + rest
            hz = []
            for x in range(2 ** B):
                fr = [(x >> (B - 1 - q)) & 1 for q in range(B)]
                oo = M.xrun(ll, M.PR + fr + cw[B:], M.Z)
                r = follow(M, oo, 40) if oo[0] != "halt" else "halt"
                if r == "halt":
                    fs = "".join(map(str, fr))
                    danger[fs] = danger.get(fs, 0) + 1
                    hz.append(fs)
            dist = min((sum(a != b for a, b in zip(f, h)) for h in hz), default=None)
            print("event", ev, "K", K, "R%16", R % 16, "front", "".join(map(str, cw[:30])), "halting fronts", len(hz),
                  "distance", dist, "real", "halt" if o2[0] == "halt" else "ok", flush=True)
        o = o2
    print(m, "events", ev, "B", B)
    print("real fronts:", sorted(real.items(), key=lambda a: -a[1]))
    print("halting fronts (events where they halt):", sorted(danger.items(), key=lambda a: -a[1])[:40])
    print("real fronts that halt somewhere:", [f for f in real if f in danger])

if __name__ == "__main__":
    main()
