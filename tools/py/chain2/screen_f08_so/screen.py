#!/usr/bin/env python3
"""chain2x screen: run chain2x (NW=32) on each target machine, both orientations, SECS seconds each.
Usage: screen.py SHARD NSHARDS SECS.  Checkpoint: $LR_CKPT/results.json (dict key 'machine|mirror')."""
import os, sys, json, subprocess, tempfile, shutil, re, time
shard, nsh, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
ck = os.environ.get("LR_CKPT", "ckpt"); os.makedirs(ck, exist_ok=True)
rp = os.path.join(ck, "results.json")
res = json.load(open(rp)) if os.path.exists(rp) else {}
ms = [l.split()[0] for l in open("targets.txt") if l.strip()]
items = [(m, mir) for i, m in enumerate(ms) if i % nsh == shard for mir in (0, 1)]
def save():
    tmp = rp + ".tmp"; json.dump(res, open(tmp, "w"), indent=1); os.rename(tmp, rp)
    p = os.path.join(ck, "PROGRESS.tmp"); open(p, "w").write("%d/%d items\n" % (len(res), len(items))); os.rename(p, os.path.join(ck, "PROGRESS"))
for m, mir in items:
    k = "%s|%d" % (m, mir)
    if k in res: continue
    d = tempfile.mkdtemp(prefix="c2s")
    env = dict(os.environ, LR_CKPT=os.path.join(d, "ck"), LRDEEP_SAVE_S="1e9")
    cmd = ["./chain2x", m] + (["--mirror"] if mir else []) + ["--report", "5", "--memcap", "2.5e9", "--hardmem", "3.2e9"]
    t0 = time.time()
    try:
        cp = subprocess.run(cmd, cwd=os.getcwd(), env=env, capture_output=True, text=True, timeout=secs)
        out = cp.stdout; err = cp.stderr; how = "exit%d" % cp.returncode
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""); how = "timeout"; err = ""
    rep = [l for l in out.splitlines() if l.startswith("[")]
    last = rep[-1] if rep else ""
    def g(key):
        mm = re.search(r"\b%s=([^\s]+)" % key, last); return mm.group(1) if mm else None
    halt = [l for l in out.splitlines() if l.startswith("HALT")]
    r = {"how": how, "secs": round(time.time() - t0, 1), "t": g("t"), "events": g("events"), "oracles": g("oracles"),
         "exc": g("exc"), "rss": g("rss"), "halt": halt[0] if halt else None, "last": last[:300], "err": err.strip()[-200:]}
    shutil.rmtree(d, ignore_errors=True)
    res[k] = r; save()
save(); sys.exit(0)
