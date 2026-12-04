"""longrun driver: sweep the weighted closed-set decider over a shard of machines.
usage: python3 driver.py <list> <shard> <nshards>"""
import sys, os, subprocess, time, tempfile
import longrun
lst, shard, ns = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
ms = [l.split()[0] for l in open(lst) if l.strip()]
ms = ms[shard::ns]
CONFIGS = [  # (nL, nR, W, maxnz)
    (1, 1, 3, 99), (2, 2, 2, 99), (1, 3, 1, 2), (3, 1, 1, 2), (2, 3, 1, 2), (3, 2, 1, 2),
    (3, 3, 1, 2), (2, 4, 1, 2), (4, 2, 1, 2),
]
st = longrun.load(default={"done": {}, "certs": {}})
cd = tempfile.mkdtemp()
for i, m in enumerate(ms):
    if m in st["done"]: continue
    res = []
    t0 = time.time()
    for (a, b, w, nz) in CONFIGS:
        env = dict(os.environ, MAXNZ=str(nz))
        p = subprocess.run(["./wfar", "/dev/stdin", str(a), str(b), str(w), "4", "20000", "0", cd],
                           input=m + "\n", capture_output=True, text=True, env=env)
        line = p.stdout.strip()
        res.append(line)
        if line.startswith("CLOSED"):
            st["certs"][m] = open(os.path.join(cd, m + ".wcert")).read()
            break
    st["done"][m] = {"res": res, "sec": round(time.time() - t0, 1)}
    longrun.save(st, progress="%d/%d machines, %d closed" % (len(st["done"]), len(ms), len(st["certs"])))
# final results as plain text too
longrun.atomic_write("results.txt", "".join("%s %s %s\n" % (m, "CLOSED" if m in st["certs"] else "OPEN", st["done"][m]["sec"]) for m in ms))
for m, c in st["certs"].items():
    longrun.atomic_write("cert_%s.wcert" % m, c)
longrun.save(st, progress="done %d/%d machines, %d closed" % (len(st["done"]), len(ms), len(st["certs"])))  # COMMIT last
