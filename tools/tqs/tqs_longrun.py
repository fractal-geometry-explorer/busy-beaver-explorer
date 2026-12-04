#!/usr/bin/env python3
"""Run tqs for hours under the project's longrun wrapper (checkpoint contract).

The run is cut into chunks (default 10 minutes). Each chunk is a full tqs run
started from the previous chunk's kernel-checked final configuration, so the
checkpoint is just the last report (report.json in $LR_CKPT): its
final_config, its total step count, and the hash chain linking each chunk's
start to the previous chunk's end. Quick_Sim's proved rules are not carried
over; they are re-proved (and re-checked) in each chunk.

Exits 0 when a kernel-checked verdict is reached, when --stop-steps is passed,
or when the kernel refuses a move (the report then says why; rerunning would
not help). Exits 10 when the chunk deadline ($LR_DEADLINE) comes first.

  python3 /mnt/project-files/tools/longrun/longrun.py init MACHINE-tqs --machine MACHINE ... \\
      --src tools/tqs/tqs_longrun.py --src tools/tqs/tqs.py --src tools/tqs/kernel.py \\
      --src tools/tqs/fetch_quicksim.sh --src tools/tqs/quicksim-Code.sha256 \\
      --run "sh fetch_quicksim.sh >/dev/null && python3 tqs_longrun.py MACHINE --block-size 6 --stop-steps 1e500"
"""

import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tqs  # noqa: E402
import kernel as K  # noqa: E402


def write_atomic(path, text):
  with open(path + ".tmp", "w") as f:
    f.write(text)
    f.flush()
    os.fsync(f.fileno())
  os.replace(path + ".tmp", path)


def main():
  ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  ap.add_argument("machine")
  ap.add_argument("--block-size", "-n", type=int, default=0)
  ap.add_argument("--no-backsymbol", action="store_true")
  ap.add_argument("--start", help="JSON start configuration (first chunk only)")
  ap.add_argument("--stop-steps", type=tqs.parse_count, default=0, help="finish once the total step count passes this")
  ap.add_argument("--chunk-seconds", type=float, default=600)
  ap.add_argument("extra", nargs="*")
  a = ap.parse_args()

  ck = os.environ.get("LR_CKPT", "./tqs-ckpt")
  os.makedirs(ck, exist_ok=True)
  deadline = float(os.environ.get("LR_DEADLINE", time.time() + 1e9))
  path = os.path.join(ck, "report.json")
  stop = a.stop_steps

  while True:
    prev = json.load(open(path)) if os.path.exists(path) else None
    if prev is not None:
      if prev.get("finished"):
        print(json.dumps({k: prev[k] for k in ("verdict", "trust", "total_steps") if k in prev}))
        return 0
      start = prev["final_config"]
      offset = int(prev["total_steps_exact"])
      k = prev["block_size"]
    else:
      start = json.load(open(a.start)) if a.start else None
      offset = 0
      k = a.block_size or None
    left = deadline - time.time() - 90
    if left < 30:
      return 10
    secs = min(a.chunk_seconds, left)
    stop_when = (lambda st, n: K.add(n, offset) > stop) if stop else None
    rep = tqs.run(a.machine, seconds=secs, block_size=k, back=not a.no_backsymbol, extra=a.extra, start=start,
                  stop_when=stop_when)
    rep.pop("_kernel_state", None)
    rep["chunks"] = (prev or {}).get("chunks", 0) + 1
    if prev is not None:
      rep["resumed_from_sha256"] = prev["final_config_sha256"]
      if rep.get("start_config_sha256") != prev["final_config_sha256"]:
        rep["trust"] = "unchecked"
        rep["kernel_failure"] = "start does not match the previous chunk's final configuration"
    if "steps_exact" in rep:
      tot = offset + int(rep["steps_exact"])
      rep["total_steps_exact"] = str(tot)
      rep["total_steps"] = tqs.big_str(tot)
    if rep.get("trust") != "kernel-checked" or rep.get("verdict") in ("HALT", "INF"):
      rep["finished"] = True
    elif stop and int(rep["total_steps_exact"]) > stop:
      rep["finished"] = True
    write_atomic(os.path.join(ck, f"chunk-{rep['chunks']:04d}.json"), json.dumps(rep, indent=1) + "\n")
    write_atomic(path, json.dumps(rep, indent=1) + "\n")
    write_atomic(
      os.path.join(ck, "PROGRESS"),
      f"chunk {rep['chunks']} {rep.get('trust')} {rep.get('verdict')} steps {rep.get('total_steps')} "
      f"rules {rep.get('rules_verified')}/{rep.get('rules_checked')}\n",
    )
    if rep.get("finished"):
      print(json.dumps({k: rep[k] for k in ("verdict", "trust", "total_steps", "kernel_failure") if k in rep}))
      return 0


if __name__ == "__main__":
  sys.exit(main())
