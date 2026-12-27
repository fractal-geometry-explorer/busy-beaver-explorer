"""Run the end screens (endscreen.cpp) over the open holdouts. All results go to one JSONL file; rerunning continues it.

usage: python3 tools/endscreen/run.py repeat STEPS OUT.jsonl [--machines FILE] [--jobs N]
       python3 tools/endscreen/run.py shadow STEPS OUT.jsonl [--seeds N] [--machines FILE] [--jobs N]

Without --machines: every holdout with decision "open". FILE: one machine per line.
Under longrun, OUT is a name in $LR_CKPT. A unit (one machine, or one table set) is kept whole or not at all.
"""
import argparse
import concurrent.futures as cf
import glob
import itertools
import json
import os
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.join(HERE, "..", "..", "holdouts")


def open_holdouts():
    ds = (json.load(open(f)) for f in glob.glob(os.path.join(HOLD, "1RB*", "status.json")))
    return sorted({d["machine"] for d in ds if d.get("decision") == "open"})


def canonical(m):
    """(table, start, mirrored): the smallest text of the table over all state names and both orientations."""
    rows = [[r[:3], r[3:]] for r in m.split("_")]
    best = None
    for mir in (False, True):
        for perm in itertools.permutations(range(6)):      # old state i is called perm[i]
            new = [None] * 6
            for i, r in enumerate(rows):
                new[perm[i]] = "".join("---" if t == "---" else t[0] + ("LR"[t[1] == "L"] if mir else t[1])
                                       + "ABCDEF"[perm[ord(t[2]) - 65]] for t in r)
            k = ("_".join(new), "ABCDEF"[perm[0]], mir)
            if best is None or k < best:
                best = k
    return best


def table_sets(ms):
    sets = {}
    for m in ms:
        t, s, mir = canonical(m)
        sets.setdefault(t, {}).setdefault(s, []).append([m, mir])
    return {t: s for t, s in sorted(sets.items()) if len(s) > 1}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("screen", choices=["repeat", "shadow"])
    ap.add_argument("steps")
    ap.add_argument("out")
    ap.add_argument("--machines")
    ap.add_argument("--seeds", type=int, default=3)
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    a = ap.parse_args()
    out = os.path.join(os.environ.get("LR_CKPT", ""), a.out)
    exe = os.path.join(os.environ.get("TMPDIR", "/tmp"), f"endscreen-{os.getpid()}")
    subprocess.run(["g++", "-O3", "-march=native", "-o", exe, os.path.join(HERE, "endscreen.cpp")], check=True)
    ms = open(a.machines).read().split() if a.machines else open_holdouts()
    if a.screen == "repeat":
        units = {m: ["repeat", m, a.steps] for m in ms}
        extra = {}
    else:
        extra = table_sets(ms)
        units = {t: ["shadow", a.steps, str(a.seeds), t, *sorted(s)] for t, s in extra.items()}
    done = {}
    if os.path.exists(out):
        for line in open(out):
            d = json.loads(line)
            done[d.get("machine") or d["table"]] = line
    lock, last = threading.Lock(), [time.time()]

    def save():
        with open(out + ".tmp", "w") as f:
            f.writelines(done[u] for u in units if u in done)
        os.rename(out + ".tmp", out)
        if "LR_CKPT" in os.environ:
            p = os.path.join(os.environ["LR_CKPT"], "PROGRESS")
            open(p + ".tmp", "w").write(f"{a.screen} {len(done)}/{len(units)}\n")
            os.rename(p + ".tmp", p)

    def work(u):
        p = subprocess.run([exe, *units[u]], capture_output=True, text=True)
        if p.returncode:
            sys.exit(f"{u}: exit {p.returncode} {p.stderr}")
        d = json.loads(p.stdout)
        if a.screen == "shadow":
            d["members"] = extra[u]
        with lock:
            done[u] = json.dumps(d, separators=(",", ":")) + "\n"
            if time.time() - last[0] > 60:
                last[0] = time.time()
                save()

    # large table sets first, so that no worker is left alone with one at the end
    todo = sorted((u for u in units if u not in done), key=lambda u: -len(units[u]))
    print(len(units), "units,", len(todo), "to do", flush=True)
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(work, todo))
    save()
    os.remove(exe)


if __name__ == "__main__":
    main()
