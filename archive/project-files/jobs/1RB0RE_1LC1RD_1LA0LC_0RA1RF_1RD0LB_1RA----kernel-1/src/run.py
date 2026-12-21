"""Kernel-check a list of SibK chunk files (longrun job).  Each file is compiled with tools/lean/check.sh, which
stores the checked .olean in the shared Lean build cache; a marker in $LR_CKPT records each file done."""
import hashlib, os, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
CK = os.environ.get("LR_CKPT", "ckpt")
names = open("chunks.txt").read().split()
HERE = os.path.abspath("pkg")
BASE = ["Machine.lean", "Rules.lean", "Macro.lean", "Start.lean", "SibKBase.lean"]

def sha(n):
    return hashlib.sha256(open(f"{HERE}/anchor/{n}.lean", "rb").read()).hexdigest()

def verify():
    for f in os.listdir(CK):
        if f.startswith("done_"):
            n = f[5:]
            if open(f"{CK}/{f}").read().split()[0] != sha(n):
                print("bad marker", f); return 1
    return 0

if len(sys.argv) > 1 and sys.argv[1] == "--verify":
    sys.exit(verify())
os.makedirs(CK, exist_ok=True)
todo = [n for n in names if not os.path.exists(f"{CK}/done_{n}")]
for i, n in enumerate(todo):
    t = time.time()
    r = subprocess.run(["bash", f"{HERE}/tools/lean/check.sh", f"{HERE}/anchor"] + BASE + [n + ".lean"],
                       capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout[-3000:], r.stderr[-3000:]); sys.exit(2)
    tmp = f"{CK}/done_{n}.tmp"
    open(tmp, "w").write(f"{sha(n)} {time.time() - t:.0f}s\n")
    os.rename(tmp, f"{CK}/done_{n}")
    done = len(names) - len(todo) + i + 1
    open(f"{CK}/PROGRESS.tmp", "w").write(f"{done}/{len(names)} chunk files checked (last {n}, {time.time() - t:.0f} s)\n")
    os.rename(f"{CK}/PROGRESS.tmp", f"{CK}/PROGRESS")
    print(n, "ok", round(time.time() - t), "s", flush=True)
sys.exit(0)
