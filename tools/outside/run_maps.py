"""Run holdouts/<machine>/outside/dm_map.lean natively and record how far each map gets.

usage: python3 tools/outside/run_maps.py SECONDS [-j N] [MACHINE...]      (default: every machine in maps.json)

Writes tools/outside/runs.json after every machine, and keeps the longer of two runs:
  macro    macro steps made
  digits   decimal digits of the largest number in the state at the end
  end      "ran", or "stopped" if no step applied (for a DeepMind step function: the machine halts; for a program made
           of quoted rules it can also mean that a rule is missing)
  wide     true if in the first 120 states the tape was at least a hundredth as wide as that number. Then the machine
           has made at least 10^(digits - 3) steps: each cell written takes a step.
"""
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from dm_extract import LEAN, folder  # noqa: E402

LEANC = os.path.join(os.path.dirname(LEAN), "leanc")
OUT = os.path.join(HERE, "runs.json")


def run(m, seconds):
    with tempfile.TemporaryDirectory() as d:
        c, exe = os.path.join(d, "m.c"), os.path.join(d, "m")
        try:
            subprocess.run([LEAN, "-c", c, os.path.join(folder(m), "outside", "dm_map.lean")], check=True,
                           capture_output=True, timeout=300)
            subprocess.run([LEANC, "-O2", "-o", exe, c], check=True, capture_output=True, timeout=300)
            o = subprocess.run(["bash", "-c", f"ulimit -v 4000000; ulimit -s unlimited; exec {exe} {seconds}"],
                               capture_output=True, text=True, timeout=4 * seconds + 60).stdout
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as e:
            return {"error": type(e).__name__}
    r = re.search(r"^(RAN|STOP) (\d+) (\d+)", o, re.M)
    if not r:
        return {"error": "no result"}
    return {"macro": int(r.group(2)), "digits": int(r.group(3)), "end": "ran" if r.group(1) == "RAN" else "stopped",
            "wide": "WIDE true" in o, "seconds": seconds}


def main(argv):
    seconds, argv, jobs = int(argv[0]), argv[1:], 4
    if argv[:1] == ["-j"]:
        jobs, argv = int(argv[1]), argv[2:]
    with open(os.path.join(HERE, "maps.json")) as f:
        ms = argv or list(json.load(f)["machines"])
    data = {"_source": __doc__.split("Writes ")[1], "machines": {}}
    if os.path.exists(OUT):
        with open(OUT) as f:
            data = json.load(f)
    with ThreadPoolExecutor(jobs) as ex:
        for m, r in zip(ms, ex.map(lambda m: run(m, seconds), ms)):
            print(m, json.dumps(r), flush=True)
            if "error" not in r and r["macro"] >= data["machines"].get(m, {}).get("macro", 0):
                data["machines"][m] = r
                with open(OUT, "w") as f:
                    json.dump(data, f, indent=0, sort_keys=True)
                    f.write("\n")


if __name__ == "__main__":
    main(sys.argv[1:])
