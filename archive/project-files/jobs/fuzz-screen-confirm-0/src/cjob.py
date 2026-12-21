# one shard of the confirm stage: cjob.py SHARD NSHARDS W TRIALS
import sys, json, time, subprocess, os
import longrun
k, n, W, T = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
jobs = [j for i, j in enumerate(json.load(open('jobs.json'))) if i % n == k]
st = longrun.load(default={"res": {}})
last = time.time()
for m, f in jobs:
    if m in st["res"]: continue
    r = subprocess.run(['./fz2', m, T, '7', W], capture_output=True, text=True, env=dict(os.environ, FAMS=f))
    st["res"][m] = r.stdout.strip()
    if time.time() - last > 90:
        longrun.save(st, progress="%d/%d" % (len(st["res"]), len(jobs))); last = time.time()
if len(st["res"]) == len(jobs):
    longrun.atomic_write("results.json", json.dumps(st["res"]))
longrun.save(st, progress="%d/%d" % (len(st["res"]), len(jobs)))
if len(st["res"]) == len(jobs):
    sys.exit(0)
sys.exit(3)
