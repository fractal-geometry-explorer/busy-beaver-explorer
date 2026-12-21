#!/usr/bin/env python3
"""Clean rebuild of every lean/check.sh folder in busy-beaver-explorer at a pinned commit (brainstorm item 44).
Checkpoint: $LR_CKPT/results.tsv (time, script, exit code, seconds, sorry warnings, warnings, errors) and
$LR_CKPT/fail/<id>.log (tail of the log of each failing folder).  Shared build cache off: a private, initially empty
cache dir on local disk (so the library is built once per chunk, every machine module is compiled fresh)."""
import os, subprocess, sys, time, threading, concurrent.futures as cf, re
COMMIT = os.environ.get("RECHECK_COMMIT", "a2ae6b0e")
LIST = os.environ.get("RECHECK_LIST", "main")          # main: */lean/check.sh ; extra: file extra_scripts.txt
TLIM = int(os.environ.get("RECHECK_TLIM", "2400"))
CK = os.environ.get("LR_CKPT", "/tmp/ck"); os.makedirs(CK + "/fail", exist_ok=True)
DEADLINE = float(os.environ.get("LR_DEADLINE", time.time() + 1e9))
WORK = "/home/user/lr-recheck"; REPO = WORK + "/repo"; LEANV = "/opt/lean-4.34.0"
def sh(c, **k): return subprocess.run(c, shell=True, check=True, **k)
os.makedirs(WORK, exist_ok=True)
if not os.path.isdir(REPO + "/.git"):
    src = "/home/user/busy-beaver-explorer"
    sh(f"git clone -q {src if os.path.isdir(src+'/.git') else 'https://github.com/fractal-geometry-explorer/busy-beaver-explorer'} {REPO}")
sh(f"cd {REPO} && (git cat-file -e {COMMIT} 2>/dev/null || git fetch -q origin main) && git checkout -q --detach {COMMIT} && git clean -qfdx")
if not os.path.exists(LEANV + "/bin/lean"):
    sh(f"cd {REPO} && (bash scripts/setup-lean.sh || sudo -n bash scripts/setup-lean.sh)")
env = dict(os.environ, LEAN=LEANV + "/bin/lean", LEANLIB=LEANV + "/lib/lean", LEAN_CACHE=WORK + "/freshcache")
os.makedirs(env["LEAN_CACHE"], exist_ok=True)
sh(f"cd {REPO} && tools/lean/check.sh > {WORK}/lib.log 2>&1", env=env)
if LIST == "main":
    todo = sorted(subprocess.run(f"cd {REPO} && find . -name check.sh -path '*/lean/check.sh' -not -path './tools/*'",
                                 shell=True, capture_output=True, text=True).stdout.split())
else:
    todo = [l.strip() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), LIST)) if l.strip() and not l.startswith("#")]
    todo = [t if t.startswith("./") else "./" + t for t in todo]
prepped = set()
def prereq(f):
    """extra scripts assume their machine's lean/check.sh ran first (it builds out/); run it once per chunk"""
    d = os.path.dirname(f.split()[0])
    while d not in (".", "") and not os.path.exists(os.path.join(REPO, d, "lean/check.sh")) and not os.path.exists(os.path.join(REPO, d, "check.sh")):
        d = os.path.dirname(d)
    c = os.path.join(d, "lean/check.sh") if os.path.exists(os.path.join(REPO, d, "lean/check.sh")) else os.path.join(d, "check.sh")
    if LIST != "main" and c not in prepped and os.path.exists(os.path.join(REPO, c)) and c != f.split()[0]:
        prepped.add(c)
        subprocess.run(["bash", c], cwd=REPO, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
res_path = CK + "/results.tsv"
lines = open(res_path).read().splitlines() if os.path.exists(res_path) else []
done = {l.split("\t")[1] for l in lines}
lock = threading.Lock()
def save():
    tmp = res_path + ".tmp"
    with open(tmp, "w") as f: f.write("".join(l + "\n" for l in lines)); f.flush(); os.fsync(f.fileno())
    os.rename(tmp, res_path)
    p = CK + "/PROGRESS.tmp"; open(p, "w").write(f"{len(lines)}/{len(todo)} done, {sum(1 for l in lines if l.split(chr(9))[2]!='0')} nonzero\n"); os.rename(p, CK + "/PROGRESS")
def one(f):
    left = DEADLINE - time.time() - 90
    if left < 60: return
    lim = min(TLIM, int(left)); fid = f[2:].replace("/", "__").replace(" ", "_")
    log = f"{WORK}/logs/{fid}.log"; os.makedirs(WORK + "/logs", exist_ok=True)
    t0 = time.time()
    with open(log, "w") as lf:
        if LIST != "main": prereq(f)
        rc = subprocess.run(["timeout", str(lim), "bash"] + f.split(), cwd=REPO, env=env, stdout=lf, stderr=subprocess.STDOUT).returncode
    dt = time.time() - t0
    if rc == 124 and lim < TLIM: return          # cut by the chunk deadline, not a real timeout: redo next chunk
    t = open(log, errors="replace").read()
    s, w, e = t.count("declaration uses 'sorry'"), t.count("warning:"), t.count("error:")
    with lock:
        lines.append(f"{time.strftime('%m-%d %H:%M:%S', time.gmtime())}\t{f}\t{rc}\t{dt:.1f}\t{s}\t{w}\t{e}")
        if rc != 0 or s:
            p = f"{CK}/fail/{fid}.log.tmp"; open(p, "w").write(t[-20000:]); os.rename(p, p[:-4])
        save()
with cf.ThreadPoolExecutor(int(os.environ.get("RECHECK_JOBS", "4"))) as ex:
    list(ex.map(one, [f for f in todo if f not in done]))
done = {l.split("\t")[1] for l in lines}
if all(f in done for f in todo): sys.exit(0)
while True: time.sleep(30)   # chunk deadline near: let the wrapper end the chunk
