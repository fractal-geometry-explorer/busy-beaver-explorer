"""longrun driver: gmpmap on DeepMind's `next` for the 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF pair, gzip checkpoints.

The gmpmap checkpoint (engine.py JSON, hex numbers) is kept uncompressed on local disk only; every ~10 minutes the
engine is stopped by SIGTERM (it saves), and the file is published gzipped to $LR_CKPT/state.json.gz (the states are
sparse: 2.2 MB of JSON gzip to 35 kB). Exit 0 only when gmpmap finishes (halt, Stuck or the --steps target).
usage: python3 drive.py TARGET_STEPS        |   python3 drive.py --verify
"""
import gzip, hashlib, json, os, shutil, signal, subprocess, sys, time

SLUG = "m_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBZZZ"
CK = os.environ.get("LR_CKPT", ".")
WORK = os.path.join("/var/tmp", os.environ.get("LR_JOB", "segnext"))
os.makedirs(WORK, exist_ok=True)
W = os.path.join(WORK, "state.json")
GZ = os.path.join(CK, "state.json.gz")
env = dict(os.environ); env.pop("LR_CKPT", None)


def restore():
    if os.path.exists(GZ):
        with gzip.open(GZ, "rb") as f, open(W + ".tmp", "wb") as g:
            shutil.copyfileobj(f, g)
        os.replace(W + ".tmp", W)
    elif os.path.exists(W):
        os.remove(W)


def summary():
    d = json.load(open(W))
    st = d["state"]
    vals = [x for k, x in st] if st and isinstance(st[0], list) else st
    lab = d["labels"]
    rounds = lab.get("m2odd", 0) + lab.get("toM0", 0)
    h = hashlib.sha256(json.dumps(d["state"]).encode()).hexdigest()[:16]
    return d, rounds, h, vals


def publish():
    with open(W, "rb") as f, gzip.open(GZ + ".tmp", "wb", compresslevel=6) as g:
        shutil.copyfileobj(f, g)
    os.replace(GZ + ".tmp", GZ)
    d, rounds, h, vals = summary()
    line = ("n=%d rounds=%d max_bits=%d closest=%s@%s result=%s secs=%.0f state=%s\n"
            % (d["n"], rounds, d["max_bits"], d["closest"], d["closest_at"], d["result"], d["seconds"], h))
    with open(os.path.join(CK, "PROGRESS.tmp"), "w") as f:
        f.write(line)
    os.replace(os.path.join(CK, "PROGRESS.tmp"), os.path.join(CK, "PROGRESS"))
    # small human-readable summary as a whole file
    summ = {k: v for k, v in d.items() if k != "state"}
    summ["rounds"] = rounds
    summ["state_sha16"] = h
    with open(os.path.join(CK, "summary.json.tmp"), "w") as f:
        json.dump(summ, f)
    os.replace(os.path.join(CK, "summary.json.tmp"), os.path.join(CK, "summary.json"))
    return d


def verify():
    if not os.path.exists(GZ):
        return 0
    restore()
    r = subprocess.run(["./gmpmap", "seg.gmb", "check", W], env=env)
    return r.returncode


def main():
    if sys.argv[1] == "--verify":
        sys.exit(verify())
    target = sys.argv[1]
    restore()
    deadline = float(os.environ.get("LR_DEADLINE", time.time() + 3600))
    while True:
        left = deadline - time.time() - 120
        if left < 30:
            time.sleep(600)   # the wrapper stops the chunk at its deadline; exiting here would count as a crash
            continue
        args = ["./gmpmap", "seg.gmb", "run", "--ckpt", W, "--steps", target, "--every", "1e9"]
        p = subprocess.Popen(args, env=env)
        try:
            rc = p.wait(timeout=min(600, left))
        except subprocess.TimeoutExpired:
            p.send_signal(signal.SIGTERM)
            rc = p.wait()
            rc = None
        d = publish()
        if rc is not None:
            if rc == 0 and d["result"] != "running":
                print("finished:", d["result"], flush=True)
                sys.exit(0)
            if rc == 0 and d["result"] == "running":
                sys.exit(0)  # --steps reached
            print("gmpmap exit", rc, flush=True)
            sys.exit(2)


if __name__ == "__main__":
    main()
