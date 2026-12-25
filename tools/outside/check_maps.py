"""Compare the tapes of holdouts/<machine>/outside/dm_map.lean with the machine's own run from blank tape.

usage: python3 tools/outside/check_maps.py [-j N] [--record] [MACHINE...]      (default: every machine in maps.json)

Every tape the program prints must occur in the direct run, in the same order; the direct run stops after STEPS steps.
At least MIN tapes must be found. --record writes the number found into maps.json. Needs Lean 4.34 ($LEAN).
"""
import json
import multiprocessing
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from dm_extract import LEAN, folder  # noqa: E402

STEPS, MIN = 1200000, 7


def table(m):
    return {(i, b): None if row[3 * b:3 * b + 3] == "---" else
            (int(row[3 * b]), 1 if row[3 * b + 1] == "R" else -1, ord(row[3 * b + 2]) - 65)
            for i, row in enumerate(m.split("_")) for b in (0, 1)}


def found(m, tapes, steps=STEPS):
    """how many of the tapes occur in order in the direct run, and the step of the last one"""
    want = []
    for t in tapes:
        q, t = t.split(" ", 1)
        want.append((int(q),) + tuple(t.split("|")))
    T, tape, pos, q, lo, hi, n_found, at = table(m), {}, 0, 0, 0, 0, 0, 0
    get = lambda x: str(tape.get(x, 0))  # noqa: E731
    for n in range(steps):
        if n_found == len(want):
            break
        wq, wl, wh, wr = want[n_found]
        if q == wq and get(pos) == wh and get(pos - 1) == (wl or "0")[0] and get(pos + 1) == (wr or "0")[0]:
            if "".join(get(x) for x in range(pos - 1, lo - 1, -1)).rstrip("0") == wl and \
                    "".join(get(x) for x in range(pos + 1, hi + 1)).rstrip("0") == wr:
                n_found, at = n_found + 1, n
        a = T[q, tape.get(pos, 0)]
        if a is None:
            break
        tape[pos] = a[0]
        pos, q = pos + a[1], a[2]
        lo, hi = min(lo, pos), max(hi, pos)
    return n_found, at


def tapes(m):
    p = os.path.join(folder(m), "outside", "dm_map.lean")
    o = subprocess.run([LEAN, p], capture_output=True, text=True, timeout=300)
    if o.returncode or "error" in o.stdout:
        return None, (o.stdout + o.stderr)[:300]
    return [ln[2:] for ln in o.stdout.split("\n") if ln.startswith("C ")], ""


def main(argv):
    jobs, record = 4, "--record" in argv
    argv = [a for a in argv if a != "--record"]
    if argv[:1] == ["-j"]:
        jobs, argv = int(argv[1]), argv[2:]
    path = os.path.join(HERE, "maps.json")
    with open(path) as f:
        maps = json.load(f)
    ms = argv or list(maps["machines"])
    bad = 0
    with ThreadPoolExecutor(jobs) as lean, ProcessPoolExecutor(jobs, multiprocessing.get_context("spawn")) as direct:
        runs = [(m, lean.submit(tapes, m)) for m in ms]
        checks = []
        for m, r in runs:
            t, err = r.result()
            checks.append((m, t, err, direct.submit(found, m, t) if t else None))
        for m, t, err, r in checks:
            n, at = r.result() if r else (0, 0)
            ok = n >= min(MIN, len(t or [0] * MIN))
            bad += not ok
            if not ok or n < len(t):
                print(m, f"{n} of {len(t or [])} tapes found, the last at step {at:,}", "" if ok else "FAILED " + err)
            if record and ok:
                maps["machines"][m]["matched"] = n
    print(len(ms), "maps checked,", bad, "failed")
    if record:
        with open(path, "w") as f:
            json.dump(maps, f, indent=0, ensure_ascii=False)
            f.write("\n")
    return bad > 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
