"""Event hunt for 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA with the event engine of its twin
1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- (`py/event_engine.py`, `py/event_driver.py`).

From a sample point of the direct run: N plain sweeps at once in closed form, every other sweep one exact symbolic
sweep of THIS machine (py/digits.py).  Step counts are not kept (sweeps and digits are exact).  It also watches the
only merger that can halt (py merger_table.py of the twin, and `mergers` here): a digit x that dies after a
neighbour in phase K(y, x) = 1 with drift Delta(x, z) = 2, 6 or 10.

usage: python3 hunt.py test EVENTS          the engine against plain sweeps at every landing point
       python3 hunt.py mergers              the 15,960 mergers of the twin's table, on both tables (about 1 min)
       python3 hunt.py run SECONDS [STEPS]  from the last sample before STEPS (1e6); prints the closest dangerous pairs
"""
import importlib.util
import multiprocessing as mp
import os
import sys
import time
from collections import Counter

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
TWIN = os.path.join(HERE, "..", "..", "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---", "py")


def load(name, path):
    s = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


sys.path.insert(0, TWIN)
import merger_table as MT  # noqa: E402
E = load("engine", os.path.join(TWIN, "event_engine.py"))
from event_driver import Run  # noqa: E402
sys.path.pop(0)
nd = load("own_digits", os.path.join(HERE, "digits.py"))
S, OLD = nd.SPEC, MT.SP
S.shapes.update(OLD.shapes)
S.order = sorted(S.shapes.items(), key=lambda kv: -len(kv[1]))
E.S = S


def start(steps):
    last = None
    for step, cells in nd.twin.direct_samples(S, steps):
        a = S.parse_cells(cells)
        if a and all(w in MT.STD for w, _ in a[1]):
            last = step, a
    return last


def short(n):
    return str(n) if n < 10**12 else '10^%d' % (len(str(n)) - 1)


def show(D, L):
    return " ".join(f"[{r if r < 10**9 else '10^%d' % (len(str(r)) - 1)}]{w}" for w, r in D) + f" [{L if L < 10**9 else '10^%d' % (len(str(L)) - 1)}]"


def both(c):
    MT.SP = OLD
    a = MT.one(c)
    MT.SP = S
    return a, MT.one(c)


def main():
    cmd = sys.argv[1]
    if cmd == "mergers":
        cnt = Counter()
        with mp.Pool(4) as p:
            for a, b in p.imap(both, list(MT.cases()), chunksize=20):
                cnt[a[1], b[1], "same" if a == b else "DIFFERENT"] += 1
        print(dict(cnt))
        return
    step, a = start(float(sys.argv[3]) if len(sys.argv) > 3 else 1e6)
    R = Run(E, a[1], a[2], a[3], 0, 0, jumps=False)
    print("start at step", step, show(R.D, R.L))
    if cmd == "test":
        d, bad = a, 0
        for _ in range(int(sys.argv[2])):
            old = R.sw
            if R.step():
                print("STOP")
                break
            for _ in range(R.sw - old):
                d = S.sweep(d, carry=("S3",))[1]
            bad += (list(d[1]), d[2]) != (R.D, R.L)
        print(f"{R.events} landing points over {R.sw} sweeps against plain sweeps: {bad} mismatches")
        return
    t, seen, low, nexts = time.time(), {}, {}, 1
    while time.time() - t < float(sys.argv[2]):
        r = R.step()
        if r:
            print("STOP", r[0], "sweep", R.sw, show(R.D, R.L), flush=True)
            break
        rows = MT.drift_rows(R.D)
        ds = {i: dl for i, _, _, _, _, dl in rows}
        for i, y, x, z, K, dl in rows:
            # K = 1 and x dies before both neighbours
            if K == 1 and dl > 0 and ds.get(i - 1, -1) < 0:
                if dl not in seen:
                    seen[dl] = R.sw
                    e = 0 if R.sw < 10**10 else len(str(R.sw)) // 50 + 1
                    if e not in low or dl < low[e][0]:
                        low[e] = dl, R.sw
        if R.sw > nexts:
            nexts = R.sw * 10**50
            print("sweep", short(R.sw), "events", R.events, show(R.D, R.L)[:200], flush=True)
    for e, (dl, sw) in sorted(low.items()):
        print("smallest dangerous Delta first seen", f"at sweeps of {50 * e - 50} to {50 * e - 1} digits:" if e else "before sweep 10^10:",
              short(dl), "at sweep", short(sw))
    print(f"{len(seen)} dangerous Deltas, the last new one at sweep {short(max(seen.values(), default=0))}")
    print(f"end: {short(R.sw)} sweeps, {R.events} exact events, {len(R.D)} digits, smallest dangerous Delta "
          f"{min(seen) if seen else None}, {show(R.D, R.L)[:300]}")


if __name__ == "__main__":
    main()
