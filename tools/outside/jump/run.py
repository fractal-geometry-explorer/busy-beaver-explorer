"""Run the jump finder on the machines that have a program, and record how far each one gets.

usage: python3 tools/outside/jump/run.py SECONDS [-j N] [--race S] [--sources DIR] [--out FILE] [MACHINE...]

Every machine is first run for S seconds (default 5) with each set of options in SETS, because which cycles are found
first decides which rules are possible later. The set that got deepest then runs for SECONDS. Machines that --out
(default results.json, next to this file) already has with at least as many seconds are left out, so a run can be
continued. --sources DIR reads DIR/MACHINE.cpp (written by --export DIR) instead of calling Lean.

       python3 tools/outside/jump/run.py --table         write RESULTS.md from results.json

What is recorded for a machine:
  end          ran        still running when the time was up
               stopped    no step applied. For a DeepMind step function the machine halts; for a program made of quoted
                          rules a rule can also be missing
               never halts    a rule that repeats for ever
               number too large, one move takes too long    limits of this program
  log10_macro  log10 of the macro steps made, jumps counted in full (exact: whether that number is exact)
  digits       decimal digits of the largest number in the last state
  moves, jumps, rules, level     moves made, how many were jumps, rules used, deepest nesting of rules
  checked, bad jumps repeated by single steps during the run, and how many did not agree
  options      the set of options that got deepest
"""
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "results.json")
SETS = [[], ["--block", "1"], ["--no-multiply"], ["--lit", "3"]]
KEEP = ("end", "seconds", "moves", "jumps", "rules", "level", "log10_macro", "macro_exact", "digits", "checked", "bad")


def score(r, wide=True):
    """log10 of the machine steps that a run stands for; a number counts only if the tape is about that long"""
    return max(r.get("log10_macro", 0), r.get("digits", 0) - 3 if wide else 0)


def once(exe, seconds, options):
    checks = ["--check", "50", "--check-steps", "50000"]
    try:
        o = subprocess.run(["bash", "-c", 'ulimit -v 40000000; exec "$@"', "x", exe, "--seconds", str(seconds)] + options + checks,
                           capture_output=True, text=True, timeout=3 * seconds + 150)
    except subprocess.TimeoutExpired:
        return {"error": "timeout"}
    r = re.search(r"^RESULT (.*)$", o.stdout, re.M)
    if not r:
        return {"error": f"exit {o.returncode}"}
    r = {k: v for k, v in json.loads(r[1]).items() if k in KEEP}
    r["options"] = " ".join(options)
    if r["end"] in ("stopped", "never halts"):
        r["state"] = re.search(r"^STATE (.*)$", o.stdout, re.M)[1][:1000]
    return r


def run(m, seconds, race, sources):
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "jump")
        try:
            if sources:
                subprocess.run(["g++", "-std=c++20", "-O2", "-w", "-fpermissive", "-I", HERE, "-o", exe,
                                os.path.join(sources, m + ".cpp"), os.path.join(sources, "jump.o"), "-lgmp"], check=True, timeout=600)
            else:
                import build
                build.build(m, exe)
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as e:
            return {"error": "build: " + type(e).__name__}
        tries = [once(exe, race, s) for s in SETS] if race else []
        good = [r for r in tries if "error" not in r]
        best = max(good, key=score, default={"options": ""})
        if best.get("end") not in ("stopped", "never halts"):
            tries.append(once(exe, seconds, best["options"].split()))
        good = [r for r in tries if "error" not in r]
        if not good:
            return tries[-1]
        r = max(good, key=score)
        # a wrong jump or an end in any of the runs must be seen
        r["bad"] = sum(x["bad"] for x in good)
        r["checked"] = sum(x["checked"] for x in good)
        r["ends"] = sorted({x.get("end") or x["error"] for x in tries})
        r["asked"] = seconds
        return r


def write(path, data, progress):
    for p, text in ((path, json.dumps(data, indent=0, sort_keys=True) + "\n"), (os.path.join(os.path.dirname(path), "PROGRESS"), progress)):
        if p == path or "LR_CKPT" in os.environ:
            with open(p + ".tmp", "w") as f:
                f.write(text)
            os.replace(p + ".tmp", p)


def machines():
    with open(os.path.join(os.path.dirname(HERE), "maps.json")) as f:
        return list(json.load(f)["machines"])


def export(d):
    import build
    os.makedirs(d, exist_ok=True)

    def one(m):
        with tempfile.TemporaryDirectory() as t:
            text = build.compile_lean(m, t)
            with open(os.path.join(t, "m.lean")) as f, open(os.path.join(d, m + ".cpp"), "w") as g:
                g.write(build.extract(text, f.read()))
    with ThreadPoolExecutor(4) as ex:
        list(ex.map(one, machines()))


def main(argv):
    if argv[0] == "--export":
        return export(argv[1])
    if argv[0] == "--table":
        import table
        return table.main()
    seconds, argv, jobs, race, sources, out = int(argv[0]), argv[1:], 4, 5, None, OUT
    while argv[:1] and argv[0].startswith("-"):
        k, v = argv[:2]
        if k == "-j":
            jobs = int(v)
        elif k == "--race":
            race = int(v)
        elif k == "--sources":
            sources = v
        elif k == "--out":
            out = v
        else:
            sys.exit(f"unknown option {k}")
        argv = argv[2:]
    ms = argv or (sorted(f[:-4] for f in os.listdir(sources) if f.endswith(".cpp")) if sources else machines())
    data = {}
    if os.path.exists(out):
        with open(out) as f:
            data = json.load(f)
    todo = [m for m in ms if data.get(m, {}).get("asked", 0) < seconds]
    if sources:
        subprocess.run(["g++", "-std=c++20", "-O2", "-w", "-c", "-o", os.path.join(sources, "jump.o"), os.path.join(HERE, "jump.cpp")], check=True)
    else:
        import build
        build.engine()
    with ThreadPoolExecutor(jobs) as ex:
        for m, r in zip(todo, ex.map(lambda m: run(m, seconds, race, sources), todo)):
            print(time.strftime("%H:%M:%S"), m, json.dumps(r), flush=True)
            if "error" in r and m in data:
                continue
            if m not in data or score(r) >= score(data[m]) or r["bad"] or set(r["ends"]) & {"stopped", "never halts"}:
                data[m] = r
            data[m]["asked"] = seconds
            write(out, data, f"{sum(x.get('asked', 0) >= seconds for x in data.values())} of {len(ms)} machines, "
                             f"{sum(x.get('bad', 0) for x in data.values())} wrong jumps, "
                             f"{sum(x.get('end') in ('stopped', 'never halts') for x in data.values())} ended")


if __name__ == "__main__":
    main(sys.argv[1:])
