#!/usr/bin/env python3
"""The near-end orbits of the three slow-twin machines that had none, against exact runs, and the cycles they end in.

    g++ -O2 -fopenmp -o nearend ../1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/c/nearend.cpp
    g++ -O3 -march=native -fopenmp -o jump ../1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/jump.cpp
    python3 py/nearend_twins.py events ./nearend ./jump [list steps]    # each event of the exact run against the orbit's
    python3 py/nearend_twins.py recorded ./nearend                      # the same with data/exact-events.txt (this machine)
    python3 py/nearend_twins.py cycles ./nearend                        # which cycle each start ends in

An event is a list state in which E reads the last 1.  The orbit (heuristic: it keeps the nearest 2,500 letters at every epoch end)
must give the same events in the same order: with or without a crossing going on, and the same 16 nearest letters.
"""
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
RESTART = os.path.join(HERE, "..", "c", "restart_eo.txt")
THIS = "1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE"
# machine: the start for nearend.cpp, for jump.cpp, and TABLE, TURN, HF for the stretches after a failure of the list program
RUNS = {THIS: (open(RESTART).read().strip(), "@" + RESTART, dict(TABLE=THIS, TURN="F", HF="60000")),
        "1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD": ("baba:0", "baba:0", {}),
        "1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD": ("C", "C", {})}
E_TABLE = "1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA"
EVENT = re.compile(r"E reads the last 1, (during a crossing|no crossing).*near ([01]+)")


def orbit(exe, start, extra, epochs, kmax=2500, dump=None):
    env = dict(os.environ, START=start, **extra)
    if dump:
        env["DUMP"] = dump
    if len(start) > 2500:
        kmax = 5000
    return subprocess.run([exe, "orbit", str(epochs), str(kmax), "1500", "4"], capture_output=True, text=True, env=env).stdout


def events(text):
    return [(m[1], m[2][:16]) for m in map(EVENT.search, text.splitlines()) if m]


def compare(name, model, exact):
    good = sum(x == y for x, y in zip(model, exact))
    print(f"{name}: {good} of {len(exact)} events of the exact run agree", flush=True)
    return good == len(exact)


def main(argv):
    ok = True
    if argv[0] == "events":
        steps = argv[3] if len(argv) > 3 else "30000000"
        for m, (s, j, extra) in RUNS.items():
            with tempfile.TemporaryDirectory() as tmp:
                out = subprocess.run([os.path.abspath(argv[2]), "run", steps], capture_output=True, text=True, cwd=tmp,
                                     env=dict(os.environ, START=j, LB="12"))
            ok &= compare(m, events(orbit(argv[1], s, extra, 60)), events(out.stdout + out.stderr))
    elif argv[0] == "recorded":
        s, _, extra = RUNS[THIS]
        ok = compare(THIS, events(orbit(argv[1], s, extra, 60)), events(open(os.path.join(HERE, "..", "data", "exact-events.txt")).read()))
    elif argv[0] == "cycles":
        def cycle(start, extra, period, epochs):
            with tempfile.TemporaryDirectory() as tmp:
                orbit(argv[1], start, extra, epochs, dump=tmp + "/d")
                rows = [r.split() for r in open(tmp + "/d")]
            keys = [(r[1], r[4][:1000]) for r in rows]
            same = keys[-period:] == keys[-2 * period:-period]
            return same, keys[-period:]
        e = cycle("E", dict(TABLE=E_TABLE, TURN="A", HF="60000"), 86, 260)
        a = cycle("A", {}, 17, 80)
        for name, ref, runs in ((E_TABLE, e, [(THIS, 86, 260)]), ("start A", a, [(m, 17, 80) for m in list(RUNS)[1:]])):
            print(f"{name}: period {len(ref[1])}: {ref[0]}")
            for m, p, n in runs:
                same, k = cycle(RUNS[m][0], RUNS[m][2], p, n)
                joined = any(k == ref[1][i:] + ref[1][:i] for i in range(p))
                print(f"{m}: period {p}: {same}; the same cycle as {name} (nearest 1,000 letters): {joined}", flush=True)
                ok &= same and joined
        ok &= e[0] and a[0]
    sys.exit(not ok)


if __name__ == "__main__":
    main(sys.argv[1:])
