"""Long run of the phase map (py/phasefast.py, same results as py/phasemap.py) past phase 800, as a resumable longrun job (notes/long-runs.md).

    python3 odorun.py --target N            run (resumes from $LR_CKPT/state.json, else from the phase-800 seed)
    python3 odorun.py --verify              replay the last phase of the checkpoint and compare (exit 1 if not equal)

Checkpoint ($LR_CKPT, all files replaced by rename):
  state.json     the current phase start (n, t, K, Z, c, len, w as hex) and the one before it (for --verify)
  phases.jsonl   one line per phase from 801 on: n, c, len, log10 t, K bits, zero-run lengths of w mod 4 that occur,
                 the last 4 run-length tokens of w, and the length of the last 1-block
  words/w_<n>.rle  w as run lengths ("<first bit>:<r1>,<r2>,...") every 100 phases and at every event (c != 2)
  RESULT.json    written when the job ends: target reached, or HALT with the message
Exit 0 when the target phase is reached or a halt is found.
"""
import itertools
import json
import math
import os
import sys
sys.set_int_max_str_digits(0)  # step counts pass 4300 digits near phase 7140
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import phasemap as P  # noqa: E402
import phasefast as F  # noqa: E402
ENGINE = P if os.environ.get("ODORUN_ENGINE") == "phasemap" else F

CK = os.environ.get("LR_CKPT", os.path.join(HERE, "ckpt"))
SEED = os.environ.get("ODORUN_SEED",
                      "/mnt/project-files/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/phasemap_ckpt_phase800.json")


def atomic(name, data):
    path = os.path.join(CK, name)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + ".tmp", "w") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(path + ".tmp", path)


def runs(w):
    return [(k, len(list(g))) for k, g in itertools.groupby(w)]


def rle_text(w):
    r = runs(w)
    return f"{r[0][0] if r else 0}:" + ",".join(str(n) for _, n in r)


def summary(n, t, K, Z, c, w):
    r = runs(w)
    zm = sorted({n0 % 4 for b, n0 in r if b == 0})
    last1 = next((n0 for b, n0 in reversed(r) if b == 1), 0)
    return {"n": n, "c": c, "len": len(w), "log10_t": round(math.log10(t), 4), "K_bits": K.bit_length(),
            "zero_mod4": zm, "zero1mod4": 1 in zm, "tail": " ".join(f"{b}^{m}" for b, m in r[-4:]), "last1": last1}


def load():
    p = os.path.join(CK, "state.json")
    if os.path.exists(p):
        return json.load(open(p))
    d = json.load(open(SEED))
    return {"cur": d, "prev": None}


def verify():
    st = load()
    if st["prev"] is None:
        print("no previous phase stored; seed only")
        return 0
    a = st["prev"]
    g = ENGINE.phases((a["n"], a["t"], a["K"], a["Z"], bytes.fromhex(a["w"])))
    n, t, K, Z, w, c = next(g)
    b = st["cur"]
    ok = (n, t, K, Z, w.hex(), c) == (b["n"], b["t"], b["K"], b["Z"], b["w"], b["c"])
    print("replay of phase", a["n"], "->", n, "agrees" if ok else "DISAGREES")
    return 0 if ok else 1


def main():
    if "--verify" in sys.argv:
        sys.exit(verify())
    target = int(sys.argv[sys.argv.index("--target") + 1])
    if P._lib is None:
        sys.exit("C sweep did not load")
    os.makedirs(CK, exist_ok=True)
    st = load()
    lines_p = os.path.join(CK, "phases.jsonl")
    lines = open(lines_p).read().splitlines() if os.path.exists(lines_p) else []
    lines = [x for x in lines if json.loads(x)["n"] <= st["cur"]["n"]]
    cur = st["cur"]
    if cur["n"] >= target:
        atomic("RESULT.json", json.dumps({"done": True, "n": cur["n"]}))
        return
    last_save = 0
    t0 = time.time()
    try:
        for n, t, K, Z, w, c in ENGINE.phases((cur["n"], cur["t"], cur["K"], cur["Z"], bytes.fromhex(cur["w"]))):
            new = {"n": n, "t": t, "K": K, "Z": Z, "c": c, "len": len(w), "w": w.hex()}
            st = {"cur": new, "prev": cur}
            cur = new
            s = summary(n, t, K, Z, c, w)
            lines.append(json.dumps(s))
            if n % 100 == 0 or c != 2:
                atomic(f"words/w_{n}.rle", rle_text(w) + "\n")
            print(json.dumps(s), round(time.time() - t0, 1), flush=True)
            if time.time() - last_save > 60 or n >= target or c != 2:
                atomic("phases.jsonl", "\n".join(lines) + "\n")
                atomic("state.json", json.dumps(st))
                atomic("PROGRESS", f"phase {n} len {len(w)} log10t {s['log10_t']} last1 {s['last1']} "
                                   f"events_since_800 {sum(1 for x in lines if json.loads(x)['c'] != 2)}\n")
                last_save = time.time()
            if n >= target:
                atomic("RESULT.json", json.dumps({"done": True, "n": n}))
                return
    except P.Halt as h:
        atomic("phases.jsonl", "\n".join(lines) + "\n")
        atomic("state.json", json.dumps(st))
        atomic("RESULT.json", json.dumps({"halt": str(h), "after_phase": cur["n"]}))
        atomic("PROGRESS", f"HALT after phase {cur['n']}\n")
        print("HALT", h, flush=True)


if __name__ == "__main__":
    main()
