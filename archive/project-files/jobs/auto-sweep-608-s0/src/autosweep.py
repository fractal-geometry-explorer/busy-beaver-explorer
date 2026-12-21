"""Sweep holdouts with rleaccel_auto (best-mode run-length accelerator), one subprocess per machine.
usage (under longrun): python3 autosweep.py MACHINES_FILE SHARD NSHARDS SECONDS"""
import json, os, subprocess, sys, time
import longrun

mf, shard, nsh, sec = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
ms = [l.split()[1] for l in open(mf) if l.strip()]
ms = ms[shard::nsh]
st = longrun.load(default={"done": {}})
last = time.time()
for m in ms:
    if m in st["done"]:
        continue
    t0 = time.time()
    try:
        p = subprocess.run([sys.executable, "rleaccel_auto.py", m, str(sec), "--json"], capture_output=True, text=True,
                           timeout=sec * 1.5 + 30)
        lines = [l for l in p.stdout.splitlines() if l.startswith("{")]
        r = json.loads(lines[-1]) if lines else {"result": "error", "stderr": p.stderr[-800:]}
    except subprocess.TimeoutExpired:
        r = {"result": "timeout"}
    r["wall"] = round(time.time() - t0, 1)
    st["done"][m] = r
    longrun.save(st, progress="%d of %d, last %s %s" % (len(st["done"]), len(ms), m[:20], r.get("log10")))
longrun.save(st, progress="DONE %d" % len(st["done"]))
