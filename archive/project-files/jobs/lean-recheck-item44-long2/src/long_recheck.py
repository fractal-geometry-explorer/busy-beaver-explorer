#!/usr/bin/env python3
"""Item 44 follow-up: the multi-hour Lean check scripts, from a fresh checkout and without the shared build cache.
Phase 1: three single-core scripts that resume from their own out/ files (check_halt.sh x2, sibling check_big.sh), in
parallel.  Phase 2: three 4-core scripts that cannot resume (check_orbit kernel, check_orbit native, check_kernel), each
started only if it fits in what is left of the chunk.  Checkpoint: $LR_CKPT/results.tsv and $LR_CKPT/fail/*.log.
Local build state (/home/user/lr-long) carries over between chunks on the same machine; after a restart it is rebuilt."""
import os, subprocess, sys, time, threading
COMMIT = os.environ.get("RECHECK_COMMIT", "a1105763")
CK = os.environ.get("LR_CKPT", "/tmp/ck"); os.makedirs(CK + "/fail", exist_ok=True)
DEADLINE = float(os.environ.get("LR_DEADLINE", time.time() + 1e9))
WORK = "/home/user/lr-long"; REPO = WORK + "/repo"; LEANV = "/opt/lean-4.34.0"
def sh(c, **k): return subprocess.run(c, shell=True, check=True, **k)
os.makedirs(WORK + "/logs", exist_ok=True)
if not os.path.isdir(REPO + "/.git"):
    src = "/home/user/busy-beaver-explorer"
    sh(f"git clone -q {src if os.path.isdir(src+'/.git') else 'https://github.com/fractal-geometry-explorer/busy-beaver-explorer'} {REPO}")
    sh(f"cd {REPO} && (git cat-file -e {COMMIT} 2>/dev/null || git fetch -q origin main) && git checkout -q --detach {COMMIT} && git clean -qfdx")
    sh(f"cd {REPO} && git apply {os.path.dirname(os.path.abspath(__file__))}/fixes.patch")   # the TM module-list fix found by this job
if not os.path.exists(LEANV + "/bin/lean"):
    sh(f"cd {REPO} && (bash scripts/setup-lean.sh || sudo -n bash scripts/setup-lean.sh)")
env = dict(os.environ, LEAN=LEANV + "/bin/lean", LEANLIB=LEANV + "/lib/lean", LEAN_CACHE=WORK + "/freshcache", JOBS="4", RESUME="1")
env["PATH"] = LEANV + "/bin:" + env["PATH"]
os.makedirs(env["LEAN_CACHE"], exist_ok=True)
H = "holdouts/"
PHASE1 = [H + "1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---/lean/check_halt.sh",
          H + "1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---/lean/check_halt.sh",
          H + "1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/lean/check_big.sh"]
O = "bb6-1RB1RA_1RC1LB/lean/"
PHASE2 = [(O + "check_orbit.sh kernel 4", 75, O + "check.sh"),          # (script, minutes it needs, prerequisite)
          (O + "check_orbit.sh native 4", 30, O + "check.sh"),
          (H + "1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA/lean/check_kernel.sh", 95, None)]
res_path = CK + "/results.tsv"
lines = open(res_path).read().splitlines() if os.path.exists(res_path) else []
done = {l.split("\t")[1] for l in lines}
lock = threading.Lock()
def save():
    t = res_path + ".tmp"; open(t, "w").write("".join(l + "\n" for l in lines)); os.rename(t, res_path)
    t = CK + "/PROGRESS.tmp"; open(t, "w").write(f"{len(lines)}/6 done, {sum(l.split(chr(9))[2] != '0' for l in lines)} nonzero\n"); os.rename(t, CK + "/PROGRESS")
def run(task, prereq=None):
    fid = task.replace("/", "__").replace(" ", "_"); log = f"{WORK}/logs/{fid}.log"
    if prereq: subprocess.run(["bash", prereq], cwd=REPO, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    t0 = time.time()
    with open(log, "a") as lf:
        lf.write(f"\n### chunk start {time.ctime()}\n"); lf.flush()
        rc = subprocess.run(["bash"] + task.split(), cwd=REPO, env=env, stdout=lf, stderr=subprocess.STDOUT).returncode
    if time.time() > DEADLINE - 100: return            # cut by the chunk end: resume next chunk
    txt = open(log, errors="replace").read()
    with lock:
        lines.append(f"{time.strftime('%m-%d %H:%M:%S', time.gmtime())}\t{task}\t{rc}\t{time.time()-t0:.0f}\t"
                     f"{txt.count(chr(39)+'sorry'+chr(39))}\t{txt.count('sorryAx')}")
        p = f"{CK}/fail/{fid}.log.tmp"; open(p, "w").write(txt[-15000:]); os.rename(p, p[:-4])   # keep every tail
        save()
th = [threading.Thread(target=run, args=(t,)) for t in PHASE1 if t not in done]
for t in th: t.start()
for t in th: t.join()
for task, mins, pre in PHASE2:
    if task in done: continue
    if all(t in {l.split(chr(9))[1] for l in lines} for t in PHASE1) is False: break
    if DEADLINE - time.time() < mins * 60: break        # does not fit: wait for the next chunk
    run(task, pre)
if {l.split("\t")[1] for l in lines} >= set(PHASE1) | {t for t, _, _ in PHASE2}: sys.exit(0)
while True: time.sleep(30)
