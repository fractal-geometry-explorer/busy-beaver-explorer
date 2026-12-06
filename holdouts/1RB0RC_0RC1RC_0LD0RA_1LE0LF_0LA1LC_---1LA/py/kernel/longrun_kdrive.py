"""longrun driver: kernel-only Lean check of one machine's K*.lean files (see check_kernel.sh in the machine folder).

The checkpoint holds done.json (part file -> sha256 of its source) and the gzipped .olean of every checked part, so a
new chunk restores them and goes on with the rest.  Ends (exit 0) after KReplay/KAxioms are checked; the axioms
printout is in $LR_CKPT/axioms.txt.
usage: kdrive.py MACHINE [--verify]
"""
import os, sys, json, gzip, hashlib, subprocess, tarfile, time, glob, shutil
from concurrent.futures import ThreadPoolExecutor, as_completed
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import longrun

M = sys.argv[1]
CK = longrun.ckpt_dir()
SRC = os.path.dirname(os.path.abspath(__file__))
if "--verify" in sys.argv:
    p = os.path.join(CK, "done.json")
    if not os.path.exists(p):
        sys.exit(0)
    d = json.load(open(p))
    for k in d:
        assert os.path.exists(os.path.join(CK, "olean", k + ".olean.gz")), k
    sys.exit(0)

V = "4.34.0"
LEAN = f"/opt/lean-{V}/bin/lean"
if not os.path.exists(LEAN):
    subprocess.run(["bash", os.path.join(SRC, "setup-lean.sh")], check=True)
LEANLIB = f"/opt/lean-{V}/lib/lean"
W = f"/var/tmp/kwork-{M}"
shutil.rmtree(W, ignore_errors=True)
os.makedirs(W)
tarfile.open(os.path.join(SRC, "bundle.tar.gz")).extractall(W)
D = os.path.join(W, "holdouts", M, "lean")
env = dict(os.environ, LEAN=LEAN, LEANLIB=LEANLIB)
subprocess.run([os.path.join(D, "check.sh")], check=True, env=env, stdout=subprocess.DEVNULL)
subprocess.run([os.path.join(W, "tools/lean/check.sh"), D, "KChain.lean"], check=True, env=env, stdout=subprocess.DEVNULL)
env["LEAN_PATH"] = f"{LEANLIB}:{W}/tools/lean/out:{D}/out"

def sha(f):
    return hashlib.sha256(open(os.path.join(D, f), "rb").read()).hexdigest()

parts = sorted(os.path.basename(f) for f in glob.glob(os.path.join(D, "K*_[0-9]*.lean")) + glob.glob(os.path.join(D, "K[AP][0-9]*.lean")))
done = json.load(open(os.path.join(CK, "done.json"))) if os.path.exists(os.path.join(CK, "done.json")) else {}
os.makedirs(os.path.join(CK, "olean"), exist_ok=True)
todo = []
for f in parts:
    m = f[:-5]
    if done.get(m) == sha(f):
        with gzip.open(os.path.join(CK, "olean", m + ".olean.gz")) as g:
            open(os.path.join(D, "out", m + ".olean"), "wb").write(g.read())
    else:
        todo.append(f)


def comp(f):
    t = time.time()
    r = subprocess.run([LEAN, f, "-o", f"out/{f[:-5]}.olean"], cwd=D, env=env, capture_output=True, text=True)
    return f, r.returncode, r.stdout + r.stderr, time.time() - t

def save():
    longrun.atomic_write("done.json", json.dumps(done, indent=0))
    longrun.atomic_write("PROGRESS", f"{len([k for k in done])}/{len(parts)} parts checked\n")

with ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as ex:
    for fut in as_completed([ex.submit(comp, f) for f in todo]):
        f, rc, out, dt = fut.result()
        if rc != 0:
            print("FAILED", f, out[-3000:], flush=True)
            sys.exit(3)
        m = f[:-5]
        data = gzip.compress(open(os.path.join(D, "out", m + ".olean"), "rb").read(), 6)
        longrun.atomic_write(os.path.join("olean", m + ".olean.gz"), data)
        done[m] = sha(f)
        save()
        print(f"checked {f} in {dt:.0f} s", flush=True)

log = []
for f in ["KRules", "KArrive", "KPeriod", "KReplay", "KAxioms"]:
    if not os.path.exists(os.path.join(D, f + ".lean")):
        continue
    t = time.time()
    r = subprocess.run([LEAN, f + ".lean", "-o", f"out/{f}.olean"], cwd=D, env=env, capture_output=True, text=True)
    log.append(f"== {f}.lean ({time.time() - t:.0f} s)\n{r.stdout}{r.stderr}")
    if r.returncode != 0:
        print("".join(log), flush=True)
        sys.exit(3)
longrun.atomic_write("axioms.txt", "\n".join(log))
print("\n".join(log), flush=True)
longrun.atomic_write("PROGRESS", f"ALL CHECKED {len(parts)} parts + glue\n")
