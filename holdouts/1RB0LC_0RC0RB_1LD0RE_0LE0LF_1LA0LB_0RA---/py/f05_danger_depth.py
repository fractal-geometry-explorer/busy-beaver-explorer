"""The halting window at deeper block positions and for every residue (extends f05_danger.py).

f05_danger.py replaced blocks 1 and 2 of a real left-end list by small (a, b).  At block j a round lowers the block
by 18*5^(j-1) (list index j, the first entry being the 6 at the left end), so a deep block runs out from any value
below that, not only from a small one.  Here the pair at list positions POS, POS+1 is set to (a, 5a + d) for every
even a < A and even d in [-D, D], and the machine is run exactly (fast.run_list) for EV more left-end events.
The halting pairs are reported as (a mod 18*5^(POS-1), d).

usage: python3 f05_danger_depth.py EVENT POS A D EV [OUT.json] [PROCS]
"""
import collections
import json
import multiprocessing as mp
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fast  # noqa: E402
import frames  # noqa: E402

M = "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---"
G = {}


def one(ad):
    a, d = ad
    L = list(G["base"])
    p = G["pos"]
    L[p], L[p + 1] = a, 5 * a + d
    try:
        h, out = fast.run_list(G["fa"], L, 1e80, events=G["ev"])
    except RecursionError:
        out = "recursion"
    return a, d, out


def main(argv):
    event, pos, A, D, EV = map(int, argv[:5])
    procs = int(argv[6]) if len(argv) > 6 else 3
    fr, fa, st = frames.info(M)
    h, r, s = fast.run(M, 1e60)
    base = list(h.top[event][2])
    G.update(base=base, pos=pos, ev=EV, fa=fa)
    jobs = [(a, d) for a in range(0, A, 2) for d in range(-D, D + 1, 2) if 5 * a + d >= 0]
    t0 = time.time()
    with mp.Pool(procs) as p:
        res = p.map(one, jobs, chunksize=8)
    step = 18 * 5 ** (pos - 1)
    halts = [(a, d) for a, d, o in res if o == "halt"]
    cls = {(a % 18, d) for a, d in halts}
    valid = jobs
    out = {
        "machine": M, "event": event, "position": pos, "round_decrement": step, "blocks": len(base),
        "a_range": [0, A, 2], "d_range": [-D, D, 2], "events_run": EV, "runs": len(res),
        "outcomes": dict(collections.Counter(o for a, d, o in res)),
        "halting_classes_mod_18": sorted({(a % 18, d) for a, d in halts}),
        "pattern_extra": sorted({(a, d) for a, d in halts if (a % 18, d) not in cls})[:40],
        "pattern_missing": sorted({(a, d) for a, d in valid if (a % 18, d) in cls and (a, d) not in set(halts)})[:40],
        "recursion_cases": [[a, d] for a, d, o in res if o == "recursion"][:40],
        "seconds": round(time.time() - t0),
    }
    if len(argv) > 5 and argv[5] != "-":
        with open(argv[5], "w") as f:
            json.dump(out, f, indent=1)
            f.write("\n")
    print(json.dumps({k: v for k, v in out.items() if k != "recursion_cases"}))


if __name__ == "__main__":
    main(sys.argv[1:])
