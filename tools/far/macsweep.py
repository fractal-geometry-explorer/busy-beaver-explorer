#!/usr/bin/env python3
"""Sweep the macro-alphabet deciders (macfar, macrepwl) over machines, each with the vocabulary of its draft rule table.

    python3 macsweep.py LIST OUT.jsonl [--vocab-dir DIR] [--steps 1e8] [--jobs 4] [--quick]

LIST has one machine per line. The vocabulary is the `vocab` of DIR/MACHINE.json (a tools/ruledraft result) when that
file exists, otherwise it is chosen by ruledraft's own picker from a run of --steps steps. Two word sets are tried:
the vocabulary as spelled, and with every rotation of every word. One JSON line per machine: the first closure per
tool, or the tally of what was tried. A closure here is a candidate, to be re-checked (FAR: far_table_coq.py and
busycoq; RepWL: maccheck.py) before it is called a proof.
"""
import argparse, json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
RD = os.environ.get("RULEDRAFT", os.path.join(HERE, "..", "ruledraft"))
BIN = os.environ.get("MACBIN", "/tmp")


def build():
    for t in ("macfar", "macrepwl"):
        exe, src = os.path.join(BIN, t), os.path.join(HERE, t + ".cpp")
        if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
            subprocess.check_call(["g++", "-O2", "-std=c++17", "-o", exe, src])
    sys.path.insert(0, RD)
    import ruledraft as R
    R.build()


def pick_vocab(m, steps):
    import ruledraft as R
    _, halt, end = R.evsnap(m, steps, 10 ** 18, 10 ** 18, 4)
    total = end[0]
    if halt:
        return None
    if total < 8:
        return []
    first = max(1, total - 20000 + 1)
    every = max(1, (total - first + 1) // 40)
    raw, _, _ = R.evsnap(m, steps, first, total, 4, every=every, maxbytes=1e8)
    vocab, _ = R.choose_vocab([e["cells"] for e in raw], 12)
    return [w for w in vocab if len(w) <= 32][:16]


def rotations(ws):
    out = []
    for w in ws:
        for i in range(len(w)):
            r = w[i:] + w[:i]
            if r not in out:
                out.append(r)
    return out


def run(cmd, timeout, warm=0):
    t = time.time()
    env = dict(os.environ, WARM=str(int(warm))) if warm else None
    try:
        o = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=env).stdout.split()
        return (o[0] if o else "CRASH"), time.time() - t
    except subprocess.TimeoutExpired:
        return "TIMEOUT", time.time() - t


def far_configs(quick):
    cs = [(w, 0, 1, 1) for w in range(1, 5 if quick else 9)]
    for cap in (1, 2, 3):
        for mod in (1, 2, 3):
            if cap == 1 and mod > 1 and quick:
                continue
            for w in range(1, 4 if quick else 6):
                cs.append((w, cap, mod, 1))
    if not quick:
        cs += [(w, cap, 1, cnt) for cnt in (2, 3) for cap in (0, 2) for w in (1, 2, 3)]
    return cs


def one(m, vocab, quick, tmo, warm=0):
    """warm: start the closures from the run's configuration after about `warm` steps instead of the blank tape."""
    res = {"machine": m, "vocab": vocab, "warm": int(warm), "far": None, "repwl": None, "tally": {}}
    sets = [("spelled", vocab)]
    rot = rotations(vocab)
    if rot != vocab and len(rot) <= 40:
        sets.append(("rotations", rot))
    tally = res["tally"]
    for name, ws in sets:
        wa = ",".join(ws) if ws else "-"
        for mir in (0, 1):
            dead = set()        # a family (cap, mod, cnt) is dropped once a window runs into a limit: wider ones cost more
            for (win, cap, mod, cnt) in far_configs(quick):
                if (cap, mod, cnt) in dead:
                    tally["far SKIPPED"] = tally.get("far SKIPPED", 0) + 1
                    continue
                v, dt = run([BIN + "/macfar", m, str(mir), wa, str(win), str(cap), str(mod), str(cnt),
                             "3000000" if quick else "8000000", "200000" if quick else "500000"], tmo, warm)
                tally["far " + v] = tally.get("far " + v, 0) + 1
                if v in ("LIMIT", "TIMEOUT"):
                    dead.add((cap, mod, cnt))
                if v == "CLOSED" and not res["far"]:
                    res["far"] = {"words": name, "mirror": mir, "win": win, "cap": cap, "mod": mod, "cnt": cnt}
            if res["far"]:
                break
        for M in ((1, 2) if quick else (1, 2, 3)):
            for T in ((2, 3) if quick else (2, 3, 4, 6)):
                v, dt = run([BIN + "/macrepwl", m, wa, str(T), str(M), "100000" if quick else "200000"], tmo, warm)
                tally["repwl " + v] = tally.get("repwl " + v, 0) + 1
                if v in ("LIMIT", "TIMEOUT") and T >= 3:
                    break       # a larger threshold only keeps more exact counts
                if v == "NONHALT" and not res["repwl"]:
                    res["repwl"] = {"words": name, "T": T, "M": M}
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("list"); ap.add_argument("out")
    ap.add_argument("--vocab-dir"); ap.add_argument("--steps", type=float, default=1e8)
    ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--quick", action="store_true")
    ap.add_argument("--timeout", type=float, default=20)
    ap.add_argument("--warm", type=float, default=0, help="warm start after this many steps (0: blank tape)")
    ap.add_argument("--force", action="store_true", help="also run machines that halt during the vocabulary run")
    a = ap.parse_args()
    build()
    ms = [l.split()[0] for l in open(a.list) if l.strip() and not l.startswith("#")]
    done = set()
    if os.path.exists(a.out):
        done = {json.loads(l)["machine"] for l in open(a.out) if l.strip()}

    def job(m):
        vocab = None
        f = os.path.join(a.vocab_dir, m + ".json") if a.vocab_dir else None
        if f and os.path.exists(f):
            vocab = list((json.load(open(f)).get("vocab") or {}).values())
        else:
            vocab = pick_vocab(m, a.steps)
        if vocab is None:
            if not a.force:
                return {"machine": m, "halted": True}
            vocab = ["1", "10", "110", "100"]       # soundness controls: run the deciders on a halting machine anyway
        return one(m, vocab, a.quick, a.timeout, a.warm)

    with ThreadPoolExecutor(a.jobs) as ex, open(a.out, "a") as out:
        for r in ex.map(job, [m for m in ms if m not in done]):
            out.write(json.dumps(r) + "\n"); out.flush()
            print(r["machine"], "FAR" if r.get("far") else "-", "REPWL" if r.get("repwl") else "-", r.get("tally"), flush=True)


if __name__ == "__main__":
    main()
