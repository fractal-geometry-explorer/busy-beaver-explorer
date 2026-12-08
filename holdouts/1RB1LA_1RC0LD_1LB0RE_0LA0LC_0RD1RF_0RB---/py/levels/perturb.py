"""Perturbation test (how fragile is the non-halting?).  Takes snapshots of the real run (direct rounds of
levelsim.py up to MAXSTEPS), keeps one per distinct local shape (the skeleton of the last 60 characters of the
snapshot), and from each one runs the machine (rle.py, exact) for R rounds after changing one number:
  mode 'res': the reservoir (last run) set to every value 0..K;
  mode 'run': each of the last 8 numbers of the snapshot (runs t^n, the t^2 inside a D included) set to every
  value 0..K, one at a time (0 deletes the run).
Prints every halt found and a summary.

usage: python3 perturb.py MODE MAXSTEPS K R [WORKER NWORKERS [WALLSECONDS]]
(with WALLSECONDS the test stops at that time and reports how many shapes it finished)
"""
import re, sys, time
from levelsim import run, Sim, to_stack, DTOK, fmt

mode, maxsteps, K, R = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
w, nw = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
wall = float(sys.argv[7]) if len(sys.argv) > 7 else None
snaps = {}


def lg(r, s, g):
    f = fmt(g)
    k = re.sub(r'\d+', '#', f)[-60:]
    if k not in snaps:
        snaps[k] = (r, g)


run(maxsteps, log=lg)


def tk_of(g):
    tk = []
    for x in g:
        if x[0] == 't':
            tk.append(x[1])
        elif x[0] == 'U':
            for _ in range(x[2]):
                tk.append(x[1]); tk.extend(DTOK)
        elif x[0] == 'D':
            tk.extend(DTOK)
        else:
            tk.append(x[1])
    return tk


tests = halts = done = 0
t0 = time.time()
for j, (k, (r, g)) in enumerate(sorted(snaps.items())):
    if j % nw != w:
        continue
    if wall and time.time() - t0 > wall:
        break
    tk = tk_of(g)
    ints = [i for i, x in enumerate(tk) if isinstance(x, int)]
    targets = [ints[-1]] if mode == 'res' else ints[-8:]
    if mode == 'res' and not isinstance(tk[-1], int):
        continue
    for i in targets:
        for v in range(K + 1):
            tk2 = list(tk); tk2[i] = v; tk2 = [x for x in tk2 if x != 0]
            S = Sim(); S.L = to_stack(tk2); S.q = 4; S.d = 1
            rr = n = 0
            while not S.halted and rr < R and n < 3 * 10**6:
                S.step(); n += 1
                if not S.R and S.d == 1 and S.q == 4:
                    rr += 1
            tests += 1
            if S.halted:
                halts += 1
                print("HALT from round", r, "item", i, "set to", v, "after", rr, "rounds:", fmt(g)[-150:], flush=True)
    done += 1
print("mode", mode, "shapes", len(snaps), "worker", w, "of", nw, "shapes done", done, "tests", tests, "halts", halts,
      flush=True)
