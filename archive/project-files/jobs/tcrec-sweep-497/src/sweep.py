"""Sweep tools/c/rleaccel.cpp --tc (record test for translated cyclers) over the open holdouts: K = auto,
SECS seconds each, 4 at a time.  One result file per machine in $LR_CKPT/res; exit 0 when every machine has one."""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
SECS = int(os.environ.get("TC_SECS", "150"))
CK = os.environ.get("LR_CKPT", "/tmp/tcck")
DEAD = float(os.environ.get("LR_DEADLINE", time.time() + 10 ** 9))
RES = os.path.join(CK, "res"); os.makedirs(RES, exist_ok=True)
ms = [l.split()[0] for l in open("open.txt") if l.strip() and not l.startswith("#")]
todo = [m for m in ms if not os.path.exists(os.path.join(RES, m + ".txt"))]
def one(m):
    if time.time() + SECS + 60 > DEAD:
        return
    t = time.time()
    try:
        p = subprocess.run(["./rleaccel", m, "auto", "1e18", "--seconds", str(SECS), "--tc"], capture_output=True,
                           text=True, timeout=SECS + 120)
        out = p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        out = "TIMEOUT"
    tmp = os.path.join(RES, m + ".txt.tmp")
    with open(tmp, "w") as f:
        f.write("%s\t%.0fs\n%s" % (m, time.time() - t, out))
    os.rename(tmp, os.path.join(RES, m + ".txt"))
    done = len(os.listdir(RES))
    tmp = os.path.join(CK, "PROGRESS.tmp")
    with open(tmp, "w") as f:
        f.write("%d/%d machines\n" % (done, len(ms)))
    os.rename(tmp, os.path.join(CK, "PROGRESS"))
with ThreadPoolExecutor(4) as ex:
    list(ex.map(one, todo))
left = [m for m in ms if not os.path.exists(os.path.join(RES, m + ".txt"))]
if left:
    time.sleep(max(0, DEAD - time.time() + 30))   # the wrapper ends the chunk
    sys.exit(3)
sys.exit(0)
