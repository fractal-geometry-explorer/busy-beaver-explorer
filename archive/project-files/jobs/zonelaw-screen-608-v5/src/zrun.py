"""Run zonelaw.py over a machine list as a longrun job (see /mnt/project-files/notes/long-runs.md).

usage (inside a longrun job whose src/ holds zsnap, zonelaw.py, longrun.py and the list):
  python3 zrun.py LIST STEPS
Writes results.jsonl (one line per machine, in list order) to $LR_CKPT when done.
"""
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

import longrun
import zonelaw

os.environ.setdefault("ZSNAP", os.path.abspath("zsnap"))
zonelaw.ZSNAP = os.environ["ZSNAP"]


def main():
    ms = [l.split()[-1] for l in open(sys.argv[1]) if l.strip()]
    steps = int(float(sys.argv[2]))
    st = longrun.load(default={"done": {}})
    todo = [m for m in ms if m not in st["done"]]
    last = time.time()
    with ProcessPoolExecutor(os.cpu_count()) as ex:
        futs = {m: ex.submit(zonelaw._job, (m, steps)) for m in todo}
        for m in todo:
            st["done"][m] = futs[m].result()
            if time.time() - last > 120:
                longrun.save(st, progress="%d/%d machines" % (len(st["done"]), len(ms)))
                last = time.time()
    out = "".join(json.dumps(st["done"][m]) + "\n" for m in ms)
    longrun.atomic_write("results.jsonl", out.encode())        # before save(), which writes COMMIT last
    longrun.save(st, progress="%d/%d machines, done" % (len(st["done"]), len(ms)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
