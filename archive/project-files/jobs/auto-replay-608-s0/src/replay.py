"""Replay rleaccel_auto schedules (claims check). usage: python3 replay.py sel.json SHARD NSHARDS"""
import json, subprocess, sys, time
import longrun
sel = json.load(open(sys.argv[1]))[int(sys.argv[2])::int(sys.argv[3])]
st = longrun.load(default={"done": {}})
for m, sched, macro in sel:
    if m in st["done"]:
        continue
    t0 = time.time()
    p = subprocess.run([sys.executable, "rleaccel_auto.py", m, "--replay", sched, "--macro", str(macro), "--json"],
                       capture_output=True, text=True, timeout=3000)
    lines = [l for l in p.stdout.splitlines() if l.startswith("{")]
    r = json.loads(lines[-1]) if lines else {"result": "error", "stderr": p.stderr[-800:]}
    r["wall"] = round(time.time() - t0, 1)
    st["done"][m] = r
    longrun.save(st, progress="%d of %d" % (len(st["done"]), len(sel)))
longrun.save(st, progress="DONE %d" % len(st["done"]))
