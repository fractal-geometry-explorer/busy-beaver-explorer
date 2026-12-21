"""Sweep: rleaccel_rec in auto mode (K = 1..6, with and without the back symbol) on a shard of the holdouts."""
import sys, time, math, json
sys.set_int_max_str_digits(0)
import longrun
from rleaccel_rec import probe, label
shard, nshard, budget, pbudget = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
ms = [l.split()[0] for l in open("holdouts.txt") if l.strip()][shard::nshard]
st = longrun.load(default={"done": {}})
for m in ms:
    if m in st["done"]:
        continue
    t0 = time.time()
    ranked = probe(m, pbudget)
    s = ranked[0]
    while s.halted is None and s.nonhalt is None and time.time() - t0 < budget:
        s.run(s.nmacro + 20000)
    st["done"][m] = {"K": s.k, "back": s.back, "macro": s.nmacro, "log10": math.log10(max(s.steps, 1)),
                     "seconds": round(time.time() - t0, 1), "status": "HALT" if s.halted else (s.nonhalt or "open"),
                     "probe": [[label(r), round(math.log10(max(r.steps, 1)), 2)] for r in ranked]}
    longrun.atomic_write("results.json", json.dumps(st["done"]))
    longrun.save(st, progress="%d/%d machines" % (len(st["done"]), len(ms)))
sys.exit(0)
