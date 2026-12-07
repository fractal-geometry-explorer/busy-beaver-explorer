#!/usr/bin/env python3
"""Copy the per-machine outcome of the sweeps whose logs live outside the repository (the project's shared folder,
/mnt/project-files) into small TSVs under extracts/, one line per machine: machine, class, detail.

Usage: python3 holdouts/negative_results/extract.py [ROOT [NAME ...]]   (ROOT defaults to /mnt/project-files;
NAMEs pick extractors, e.g. armc_big closedjump morphic)
Run it again after a sweep finishes, then build.py. Classes are those of build.py (nothing, halt, limit, depth,
candidate, closed)."""
import json, os, re, sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else "/mnt/project-files"
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "extracts")


def P(*a):
    return os.path.join(ROOT, *a)


def write(name, rows):
    with open(os.path.join(OUT, name + ".tsv"), "w") as f:
        for m in sorted(rows):
            c, d = rows[m]
            f.write(f"{m}\t{c}\t{d}\n")
    print(name, len(rows))


def modrle():
    """remainder-shields/sweep{1,2,3}.txt: 'M NONE [limits=n]' (NONE = no setting closes the machine)."""
    total = {}
    for k, label in ((1, "modrle"), (2, "modrle2 (bottom sentinel)"), (3, "modrle3 (pair tails)")):
        for line in open(P("remainder-shields", f"sweep{k}.txt")):
            t = line.split()
            if not t:
                continue
            m, res = t[0], t[1]
            lim = next((x.split("=")[1] for x in t[2:] if x.startswith("limits=")), None)
            e = total.setdefault(m, {"closed": False, "parts": []})
            if res != "NONE":
                e["closed"] = True
                e["parts"].append(f"{label}: {res}")
            else:
                e["parts"].append(f"{label}: none" + (f" ({lim} settings hit a cap)" if lim and lim != "0" else ""))
    write("modrle", {m: ("closed" if e["closed"] else "nothing", "; ".join(e["parts"])) for m, e in total.items()})


def contractsat():
    """contractsat/screen-n8-w12.tsv: M direction n w NONE|... ."""
    r = {}
    for line in open(P("contractsat", "screen-n8-w12.tsv")):
        t = line.rstrip("\n").split("\t")
        if len(t) < 5:
            continue
        r.setdefault(t[0], []).append((t[1], t[4]))
    out = {}
    for m, v in r.items():
        hits = [d for d, res in v if res != "NONE"]
        out[m] = ("closed", "table found: " + ",".join(hits)) if hits else \
            ("nothing", "no table with 8 classes and window 12 (" + ", ".join(d for d, _ in v) + ")")
    write("contractsat", out)


def xseq():
    """notes/xseq-screen-608-20261203.txt (both sides) and xseq-bounded-open-20261203.txt (machines that look closed)."""
    sides = {}
    for line in open(P("notes", "xseq-screen-608-20261203.txt")):
        if not line.startswith("side="):
            continue
        kv = dict(x.split("=", 1) for x in line.split() if "=" in x)
        m = line.split()[1]
        sides.setdefault(m, {})["RL"[int(kv["side"])]] = int(kv["distinct2"])
    cand = {}
    for line in open(P("notes", "xseq-bounded-open-20261203.txt")):
        if line.startswith("#") or not line.strip():
            continue
        m = line.split()[0]
        fam = line.split("family=", 1)[1].strip() if "family=" in line else ""
        d2 = re.search(r"d2=(\d+)", line).group(1)
        cand[m] = f"crossing sequences look closed (d2={d2}); {fam}"
    out = {}
    for m, s in sides.items():
        txt = ", ".join(f"{k} side d2={v}" for k, v in sorted(s.items()))
        out[m] = ("candidate", cand[m]) if m in cand else ("nothing", "crossing sequences keep growing at 1e8 steps (" + txt + ")")
    for m in cand:
        out.setdefault(m, ("candidate", cand[m]))
    write("xseq", out)


def farrerun():
    """far-rerun/shard_*/state.json: actions tried per machine (random order over mxdys's FAR action lists)."""
    nact = sum(1 for f in ("actions_default.txt", "actions_ext.txt") for l in open(P("far-rerun", f)) if l.strip())
    out = {}
    for k in range(16):
        d = P("far-rerun", f"shard_{k}")
        if not os.path.isdir(d):
            continue
        st = json.load(open(os.path.join(d, "state.json")))
        solved = set()
        sp = os.path.join(d, "solved.txt")
        if os.path.exists(sp):
            solved = {l.split()[0] for l in open(sp) if l.strip()}
        for m, pos in st["pos"].items():
            out[m] = ("closed", "FAR certificate found") if m in solved else \
                ("limit", f"{pos} of {nact} FAR actions tried, none closed")
    write("far_rerun", out)


def armc_big():
    """notes/armc-big-open-20261207-results.txt: two ARMC runs per machine ('M UNKNOWN reason K=... | M UNKNOWN ...')."""
    out = {}
    for line in open(P("notes", "armc-big-open-20261207-results.txt")):
        parts = [x.split() for x in line.split("|") if x.strip()]
        if not parts:
            continue
        m, res = parts[0][0], []
        closed = False
        for t in parts:
            k = next((x for x in t if x.startswith("K=")), "K=?")
            d = next((x for x in t if x.startswith("D=")), None)
            closed |= t[1] not in ("UNKNOWN",)
            res.append((t[2] if t[1] == "UNKNOWN" else t[1], k + (f", {d}" if d else "")))
        txt = "; ".join(f"{k}: {r}" for r, k in res)
        if closed:
            out[m] = ("closed", txt)
        elif all(r == "halt-cut" for r, _ in res):
            out[m] = ("halt", "spurious halt in both configurations (" + txt + ")")
        else:
            out[m] = ("limit", txt)
    write("armc_big", out)


def closedjump():
    """lead26-closedjump/holdouts_blank_pass2.jsonl (certificate or null) and holdouts_fail_reasons.jsonl (why)."""
    cert = {}
    for line in open(P("lead26-closedjump", "holdouts_blank_pass2.jsonl")):
        d = json.loads(line)
        cert[d["m"]] = d["r"]
    why = {}
    for line in open(P("lead26-closedjump", "holdouts_fail_reasons.jsonl")):
        d = json.loads(line)
        why[d["m"]] = d["r"] or {}
    out = {}
    for m, r in cert.items():
        if r:
            out[m] = ("closed", "certificate found")
            continue
        w = why.get(m, {})
        fails = {k.split(":", 1)[1]: v for k, v in w.items() if ":" in k}
        txt = ", ".join(f"{v} {k}" for k, v in sorted(fails.items(), key=lambda x: -x[1]))
        ok = w.get("side ok", 0)
        out[m] = ("nothing", "no certificate to 4e6 steps, hubs 1-17 cells" +
                  (f"; at 1e6: {txt}" if txt else "; at 1e6: no hub closes") + (f", {ok} sides close" if ok else ""))
    write("closedjump", out)


def morphic():
    """morphic-detector/all.jsonl (screen of the open holdouts) and item28/cand.txt (the 47 widened on 6 Dec)."""
    wide = {l.strip() for l in open(P("morphic-detector", "item28", "cand.txt")) if l.strip()}
    out = {}
    for line in open(P("morphic-detector", "all.jsonl")):
        d = json.loads(line)
        m, end = d["m"], d["end"].split()[0]
        lim = "2e9 steps" if end == "MAXSTEPS" else "4,000 cells"
        if m in wide:
            out[m] = ("nothing", f"passed the recurrence filter (to {lim}); widened search (blocks <= 4, both directions) "
                                 "finds no iterating substitution")
        else:
            out[m] = ("nothing", f"record-moment tapes fail the uniform-recurrence filter (to {lim})")
    write("morphic", out)


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    only = sys.argv[2:]  # optional: names of the extractors to run
    for f in (modrle, contractsat, xseq, farrerun, armc_big, closedjump, morphic):
        if not only or f.__name__ in only:
            f()
