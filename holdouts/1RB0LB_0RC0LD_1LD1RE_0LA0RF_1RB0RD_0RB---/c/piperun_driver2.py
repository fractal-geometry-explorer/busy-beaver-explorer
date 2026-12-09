#!/usr/bin/env python3
"""Run piperun (deficit word pass with the junk-window log) in short segments; checkpoint the word (gzip), the
events and the junk-window histogram in $LR_CKPT.
usage (in a long-run job, with piperun built next to it): piperun_driver2.py TARGET SEG THREADS [a]     (a: the 1LD machine, 1011 -> 1000, every 111 halts)
verify: driver.py --check"""
import os, sys, json, gzip, subprocess, tempfile, time, hashlib
CK = os.environ.get("LR_CKPT", ".")
def aw(name, data):
    p = os.path.join(CK, name); t = p + ".tmp"
    with open(t, "wb") as f: f.write(data); f.flush(); os.fsync(f.fileno())
    os.replace(t, p)
def load():
    st = json.load(open(os.path.join(CK, "state.json")))
    w = gzip.open(os.path.join(CK, "word.gz")).read()
    return st, w
def check():
    st, w = load()
    assert len(w) == st["length"] + 1 and w.endswith(b"\n"), "length"
    assert set(w[:-1]) <= {48, 49}, "alphabet"
    assert w.startswith(b"10") and w[-2:-1] == b"1", "ends"
    assert hashlib.sha256(w).hexdigest() == st["sha256"], "sha"
    print("ok round", st["round"], "length", st["length"])
if sys.argv[1] == "--check":
    check(); sys.exit(0)
TARGET = int(sys.argv[1]); SEG = int(sys.argv[2]); NT = sys.argv[3]
env = dict(os.environ)
if len(sys.argv) > 4 and sys.argv[4] == "a": env["PIPE_MODE_A"] = "1"
st, w = load()
st.setdefault("events", []); st.setdefault("near", []); st.setdefault("hist", {}); st.setdefault("misc", {})
tmp = tempfile.mkdtemp(prefix="pr_")
inp = os.path.join(tmp, "in.txt"); out = os.path.join(tmp, "out.txt")
open(inp, "wb").write(w); del w
while st["round"] < TARGET and not st.get("halt"):
    r0 = st["round"]; r1 = min(r0 + SEG, TARGET); t0 = time.time()
    p = subprocess.run(["./piperun", NT, str(r1), "1000000000", out, inp, str(r0)], capture_output=True, text=True, env=env)
    lines = p.stdout.splitlines()
    for l in lines:
        if l.startswith(("JUNK", "1011", "111")): st["events"].append(l)
        elif l.startswith("NEAR"): st["near"].append(l)
    if any(l.startswith(("STOP", "HALT")) for l in lines):
        st["halt"] = [l for l in lines if l.startswith(("STOP", "HALT"))]
        st["last_output"] = lines[-60:]
        aw("state.json", json.dumps(st, indent=0).encode()); aw("COMMIT", b"halt\n"); break
    if p.returncode != 0:
        sys.stderr.write(p.stdout[-2000:] + p.stderr[-2000:]); sys.exit(2)
    for l in lines:
        f = l.split()
        if l.startswith("HIST"): k = f[1] + "," + f[2]; st["hist"][k] = st["hist"].get(k, 0) + int(f[3])
        elif l.startswith("MISC"):
            for i in range(1, len(f), 2): st["misc"][f[i]] = st["misc"].get(f[i], 0) + int(f[i + 1])
    done = [l for l in lines if l.startswith("DONE")]
    assert done and done[-1].split()[1] == str(r1), lines[-3:]
    w = open(out, "rb").read()
    st.update(round=r1, length=int(done[-1].split("length ")[1].split(",")[0]), sha256=hashlib.sha256(w).hexdigest())
    assert len(w) == st["length"] + 1
    aw("word.gz", gzip.compress(w, 1)); del w
    aw("state.json", json.dumps(st, indent=0).encode())
    nj = sum(1 for e in st["events"] if e.startswith("JUNK"))
    nd = sum(1 for e in st["near"] if "DANGEROUS" in e)
    aw("PROGRESS", ("round %d length %d junk %d dangerous %d near %d seg %.0fs sha %s\n" % (r1, st["length"], nj, nd, len(st["near"]), time.time() - t0, st["sha256"][:12])).encode())
    aw("COMMIT", ("%d\n" % r1).encode())
    os.replace(out, inp)
sys.exit(0)
