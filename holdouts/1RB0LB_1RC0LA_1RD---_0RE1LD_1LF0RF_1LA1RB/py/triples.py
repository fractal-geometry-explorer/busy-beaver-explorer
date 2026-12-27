"""How often gliders of 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB come close to each other, in the exact particle
model (py/particles.py), run freely from its usual start.

At every return of the head to the left end the gliders (clusters of nonstandard items, the right end left out) are
listed with the gaps between them in background words.  A *pair episode* starts at a return where some gap is at
most G words after one where none was; a *triple episode* starts where two consecutive gaps are both at most G.
Three-glider collisions are the only known way to a halt (py/collide.py: 143 of 16,807 placements with gaps 0..6
halt), so triple episodes are the events that could matter.

usage (from the repository root): python3 holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/triples.py RETURNS [G]
prints a JSON summary, then one line per triple episode: (return, the three shapes, the two gaps, number of gliders).
35 million returns take about 20 minutes.
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import particles as P  # noqa: E402


def main(R, G):
    c = P.parse_return(P.returns_lines(False, 10 ** 6)[P.FIRST])
    t0, inep, inpair, eps, nret, pairs = time.time(), False, False, [], 0, 0
    for r in range(1, R + 1):
        c = P.step(c)
        cls = P.clusters_of(c["body"])[:-1]
        starts = [cl[0][0] for cl in cls]
        ends = [cl[-1][0] + cl[-1][1] + max(cl[-1][2], 0) for cl in cls]
        gaps = [(starts[k + 1] - ends[k]) // 10 for k in range(len(cls) - 1)]
        tri = [k for k in range(len(gaps) - 1) if gaps[k] <= G and gaps[k + 1] <= G]
        pr = any(g <= G for g in gaps)
        if pr and not inpair:
            pairs += 1
        inpair = pr
        if tri:
            nret += 1
            if not inep:
                k = tri[0]
                eps.append((r, [P.shape(P.render(cls[j])) for j in (k, k + 1, k + 2)], gaps[k], gaps[k + 1], len(cls)))
        inep = bool(tri)
    print(json.dumps(dict(R=R, G=G, sec=round(time.time() - t0), triple_returns=nret, triple_episodes=len(eps),
                          pair_episodes=pairs, gliders_now=len(P.clusters_of(c["body"])) - 1)))
    for e in eps:
        print(e)


if __name__ == "__main__":
    main(int(float(sys.argv[1])), int(sys.argv[2]) if len(sys.argv) > 2 else 6)
