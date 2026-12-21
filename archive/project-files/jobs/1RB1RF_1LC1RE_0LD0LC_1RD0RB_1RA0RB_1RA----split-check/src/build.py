"""Compile the Lean files of 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA--- (after the 1 MB split) with check.sh.
State: the shared build cache /mnt/project-files/lean-cache (every module compiled is stored there, so a resumed
chunk skips what is done); the checkpoint only records progress and, at the end, the log."""
import os, subprocess, sys, tarfile, time
import longrun
M = "holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean"
st = longrun.load(default={"done": False, "chunks": 0})
st["chunks"] += 1
if st["done"]:
    sys.exit(0)
work = "/var/tmp/lr-1ra-split"
if not os.path.isdir(os.path.join(work, M)):
    os.makedirs(work, exist_ok=True)
    tarfile.open("src.tgz").extractall(work)
log = open(os.path.join(work, "check.log"), "w")
p = subprocess.Popen(["bash", os.path.join(work, M, "check.sh")], stdout=log, stderr=subprocess.STDOUT,
                     env=dict(os.environ, LEAN_CACHE="/mnt/project-files/lean-cache"))
last = time.time()
while p.poll() is None:
    time.sleep(10)
    if time.time() - last > 240:
        txt = open(os.path.join(work, "check.log")).read()
        mods = [l[3:] for l in txt.splitlines() if l.startswith("== ")]
        longrun.save(st, progress="chunk %d, at %s (%d modules)" % (st["chunks"], mods[-1] if mods else "-", len(mods)))
        last = time.time()
log.close()
txt = open(os.path.join(work, "check.log")).read()
longrun.atomic_write("check.log", txt.encode())
ok = p.returncode == 0 and "ALL CHECKED" in txt
st["done"] = ok
longrun.save(st, progress="ALL CHECKED" if ok else "check.sh failed (exit %d)" % p.returncode)
sys.exit(0 if ok else 1)
