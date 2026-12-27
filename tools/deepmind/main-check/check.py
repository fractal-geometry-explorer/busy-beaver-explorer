#!/usr/bin/env python3
"""Compile a list of google-deepmind/cryptids modules in Lean and record axioms, theorem types and the machine table.

list.txt: one "<TNF name> <path>" per line. State: results.json in $LR_CKPT (one entry per finished module).
On a fresh machine it first downloads the Lean release, the repository and the Mathlib cache to /tmp/lean."""
import json, os, re, shutil, subprocess, sys, threading, time
import longrun
COMMIT, V, WORKERS = "b4d84c3c5a9561a5b5eaac611262014a367e8446", "4.35.0-rc4", 3
B = "/tmp/lean"; LEAN = f"{B}/lean-{V}-linux"; BASE = f"{B}/base-{COMMIT[:7]}"
os.environ["PATH"] = f"{LEAN}/bin:" + os.environ["PATH"]
def sh(c, **k): return subprocess.run(c, shell=True, capture_output=True, text=True, **k)
def need(c, **k):
    r = sh(c, **k)
    if r.returncode: sys.exit(f"setup failed: {c}\n{r.stdout[-1500:]}\n{r.stderr[-1500:]}")
def setup():
    os.makedirs(B, exist_ok=True)
    if not os.path.exists(f"{LEAN}/bin/lake"):
        if not shutil.which("zstd"): need("apt-get update -q; apt-get install -y -q zstd")
        need(f"curl -sfL -o l.zst https://github.com/leanprover/lean4/releases/download/v{V}/lean-{V}-linux.tar.zst && tar --zstd -xf l.zst && rm l.zst", cwd=B)
    if not os.path.exists(f"{BASE}/.ready"):
        shutil.rmtree(BASE, ignore_errors=True)
        need(f"git init -q {BASE} && cd {BASE} && git fetch -q --depth 1 https://github.com/google-deepmind/cryptids {COMMIT} && git checkout -q FETCH_HEAD")
        need("lake exe cache get", cwd=BASE)
        need("lake build BusyBeaver.Bridge BusyBeaver.BB6.Accelerations.Stack", cwd=BASE)
        open(f"{BASE}/.ready", "w").close()
    for i in range(WORKERS):
        W = f"{BASE}-w{i}"
        if not os.path.exists(f"{W}/.ready"):
            shutil.rmtree(W, ignore_errors=True)
            need(f"cp -al {BASE} {W} && rm -rf {W}/.lake/build && cp -r {BASE}/.lake/build {W}/.lake/build")
setup()
st = longrun.load(default={"done": {}})
work = [l.split() for l in open("list.txt") if l.strip()]
todo = [w for w in work if w[0] not in st["done"]]; lock = threading.Lock()
names = json.load(open(f"{BASE}/comparator/busy_beaver.json"))
names = names.get("theorem_names") or [x for v in names.values() if isinstance(v, list) for x in v]
def one(i, n, p):
    W, H = f"{BASE}-w{i}", n.replace("---", "HHH"); m = p[:-5].replace("/", "."); ns = f"BusyBeaver.M_{H}"
    s = time.time(); r = sh(f"lake build {m}", cwd=W); t = round(time.time() - s)
    if r.returncode: return {"path": p, "ok": False, "seconds": t, "log": (r.stdout + r.stderr)[-3000:]}
    th = sorted({x for x in names if x.startswith(ns + ".")}); f = f"{B}/ax{i}.lean"
    open(f, "w").write(f"import {m}\nopen BusyBeaver\n" + "".join(f"#check @{x}\n#print axioms {x}\n" for x in th))
    a = sh(f"lake env lean {f}", cwd=W); out = a.stdout + a.stderr
    open(f, "w").write(f'import {m}\nopen BusyBeaver\nexample : {ns}.target = (load_rle_machine% "{n}" : ConjectureMachines.Machine 6 2).toBB := by rfl\n')
    b = sh(f"lake env lean {f}", cwd=W)
    ax = sorted({y.strip() for z in re.findall(r"depends on axioms: \[([^\]]*)\]", out) for y in z.split(",")})
    src = sh(f"grep -nE 'native_decide|sorry|^axiom' {p}", cwd=W).stdout[:500]
    return {"path": p, "ok": True, "seconds": t, "theorems": th, "axioms": ax, "check_rc": a.returncode, "check": out[-6000:],
            "table_ok": b.returncode == 0, "table_msg": (b.stdout + b.stderr)[:500], "grep": src, "date": time.strftime("%Y-%m-%d")}
def worker(i):
    while True:
        with lock:
            if not todo: return
            n, p = todo.pop(0)
        r = one(i, n, p)
        with lock:
            st["done"][n] = r
            longrun.save(st, progress=f"{len(st['done'])}/{len(work)} modules, {sum(not x['ok'] for x in st['done'].values())} failed")
            print(n, r["ok"], r["seconds"], "s", r.get("axioms"), r.get("table_ok"), flush=True)
ts = [threading.Thread(target=worker, args=(i,)) for i in range(WORKERS)]
[t.start() for t in ts]; [t.join() for t in ts]
