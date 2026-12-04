"""Nested counter levels found automatically, by grammar compression of a run's history (driver for c/levgram.c).

c/levgram.c writes the run as macro-step tokens that do not see run lengths and compresses them with Re-Pair plus
run rules (X X .. X -> X*, exponent recorded).  A counter stacked on a counter then shows up as a run rule whose
body contains another run rule.  This module reads that grammar and measures:

* compression of the carry history, the depths reached and their decay (a base-b counter at a tape end carries
  through d digits about b^-d of the time), and `passes`, the screen used on the open holdouts;
* run depth: the longest chain of run rules nested in each other (X_1* inside the body of X_2* inside ... X_D*);
* how the run depth grows with the length of the history (budgets of macro steps a factor 10 apart): a machine with
  a fixed number of loops keeps D fixed, a counter that adds a level every so often (odometer, nested countdowns)
  gets one more level per factor of history, so D grows like a logarithm;
* for each rule on the deepest chain: its exponents (constant e: a level of base e+1, or e+1 copies per carry;
  growing: a countdown whose start value grows), and its expanded length in tokens (the ratio between levels).

usage: python3 -m bbtools.levgram MACHINE [K|auto] [--sweeps|--macro] [--budgets 1e5,1e6,1e7] [--json]
       python3 -m bbtools.levgram --sweep MACHINE_LIST OUT.jsonl      (about 10 minutes for 500 machines, 4 cores)

Three kinds of history (c/levgram.c): carries (default; one token per arrival of the head at an end of the tape,
the token being how many run-length items from that end changed since the previous arrival there), sweeps (one
token per turn of the head) and macro (one token per macro step).  Carries is the one that works: on the open
holdouts it passes all 45 base-5 marker counters (R01) and all 7 draining ternary odometers (R11), and none of
the clock-and-word, cellular-automaton or word-map families (holdouts/recent-proofs/followup/levgram.md).
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CSRC = os.path.join(HERE, "..", "..", "c", "levgram.c")
BIN = os.environ.get("LEVGRAM_BIN", "/tmp/levgram_bin")


def build():
    src = os.path.abspath(CSRC)
    if not os.path.exists(BIN) or os.path.getmtime(BIN) < os.path.getmtime(src):
        subprocess.check_call(["gcc", "-O2", "-o", BIN, src, "-lm", "-I", os.path.dirname(src)])
    return BIN


def parse(text):
    g = {"rules": {}, "base": {}, "top": []}
    for line in text.splitlines():
        if line.startswith("# machine"):
            w = line.split()
            g["K"] = int(w[4]); g["macro"] = int(w[6]); g["steps"] = float(w[8]); g["stop"] = w[10]
        elif line.startswith("# depth histogram"):
            g["dhist"] = [int(x) for x in line.split()[3:]]
        elif line.startswith("# tokens"):
            w = line.split()
            g["tokens"] = int(w[2]); g["nbase"] = int(w[4]); g["nrules"] = int(w[6]); g["ntop"] = int(w[8])
        elif line.startswith("TOP"):
            g["top"] = [int(x) for x in line.split()[1:] if x != "..."]
        elif line.startswith("T"):
            w = line.split()
            g["base"][int(w[0][1:])] = " ".join(w[1:5])
        elif line.startswith("R"):
            w = line.split()
            i = int(w[0][1:])
            if w[2].endswith("*"):
                r = {"run": True, "kids": [int(w[2][:-1])], "uses": int(w[4]), "len": float(w[8]),
                     "emin": int(w[11]), "emax": int(w[13]), "emean": float(w[15]), "en": int(w[17]),
                     "distinct": int(w[19]), "first": [int(x) for x in w[21:]]}
            else:
                r = {"run": False, "kids": [int(w[2]), int(w[3])], "uses": int(w[5]), "len": float(w[9])}
            g["rules"][i] = r
        elif line.startswith("TOP"):
            g["top"] = [int(x) for x in line.split()[1:] if x != "..."]
    return g


def run_depth(g):
    """rd[i] = number of run rules on the deepest chain of run rules from i down; best chain per rule."""
    rules, rd, below = g["rules"], {}, {}
    for i in sorted(rules):          # children always have smaller ids
        r = rules[i]
        best, arg = 0, None
        for k in r["kids"]:
            if k in rd and rd[k] > best:
                best, arg = rd[k], k
        rd[i] = best + (1 if r["run"] else 0)
        below[i] = arg
    return rd, below


def chain(g, rd, below, start):
    out, i = [], start
    while i is not None:
        r = g["rules"].get(i)
        if r is None:
            break
        if r["run"]:
            out.append(i)
        i = below.get(i)
    return out


def exp_kind(r):
    if r["distinct"] == 1:
        return "const %d" % r["emin"]
    f = r["first"]
    if len(f) >= 4 and all(b >= a for a, b in zip(f, f[1:])):
        return "rising %d..%d" % (r["emin"], r["emax"])
    if r["distinct"] <= 3:
        return "few {%d..%d}" % (r["emin"], r["emax"])
    return "varied %d..%d" % (r["emin"], r["emax"])


def levels(g, cover=0.5):
    """Rules that cover at least `cover` of the (run-collapsed) history, by length; one per scale (factor 1.5)."""
    rules = g["rules"]
    total = sum(rules[i]["len"] if i in rules else 1 for i in g["top"]) or 1
    cov = [(r["len"], i) for i, r in rules.items() if r["uses"] * r["len"] >= cover * total]
    cov.sort()
    out, last = [], 0
    for ln, i in cov:
        if ln >= 1.5 * last:
            out.append(i); last = ln
        elif rules[i]["run"] and not rules[out[-1]]["run"]:
            out[-1] = i          # same scale: show the run rule, it carries the exponents
    return out, total


def scale_profile(g, total):
    """cover[j] = share of the run-collapsed history inside occurrences of rules of length 2^j .. 2^(j+1)-1."""
    prof = {}
    for r in g["rules"].values():
        if r["len"] >= 2:
            j = int(__import__("math").log2(r["len"]))
            prof[j] = prof.get(j, 0) + r["uses"] * r["len"] / total
    return [round(min(prof.get(j, 0), 9.99), 2) for j in range(max(prof) + 1)] if prof else []


def summarize(g):
    rd, below = run_depth(g)
    D = max(rd.values()) if rd else 0
    lv, total = levels(g)
    chainv = []
    for i in lv:
        r = g["rules"][i]
        e = {"rule": i, "uses": r["uses"], "len": r["len"], "run": r["run"]}
        if r["run"]:
            e["exp"] = exp_kind(r); e["first"] = r["first"][:12]
        chainv.append(e)
    size = g["nrules"] + g["ntop"]
    prof = scale_profile(g, total)
    dh = g.get("dhist", [])
    slope = None
    pts = [(d, __import__("math").log(c)) for d, c in enumerate(dh) if d >= 1 and c > 0]
    if len(pts) >= 3:
        mx = sum(x for x, _ in pts) / len(pts); my = sum(y for _, y in pts) / len(pts)
        sxx = sum((x - mx) ** 2 for x, _ in pts)
        slope = sum((x - mx) * (y - my) for x, y in pts) / sxx if sxx else None
    maxd = max((d for d, c in enumerate(dh) if c), default=0)
    return {"dhist": dh, "slope": slope, "maxdepth": maxd, "ratio": g["tokens"] / max(1, size),
            "profile": prof, "pscales": sum(1 for x in prof if x >= 0.3),"K": g["K"], "macro": g["macro"], "steps": g["steps"], "stop": g["stop"], "tokens": g["tokens"],
            "rules": g["nrules"], "top": g["ntop"], "size": size, "run_depth": D, "scales": len(lv),
            "lmax": lv and g["rules"][lv[-1]]["len"] or 0, "collapsed": total, "chain": chainv}


def run(machine, K, budget, mode="m", data=None):
    """machine "-" with data = a list of integer tokens: compress that sequence instead of a run."""
    inp = " ".join(map(str, data)) if data is not None else None
    out = subprocess.run([build(), machine, str(K), str(int(budget)), mode], input=inp, capture_output=True,
                         text=True, check=True)
    return parse(out.stdout)


def analyse(machine, K="auto", budgets=(1e5, 1e6, 1e7), mode="c"):
    Ks = range(1, 9) if K == "auto" else [int(K)]
    best = None
    for k in Ks:
        s = summarize(run(machine, k, budgets[-1], mode))
        # prefer the block size that covers the longest history for the same number of macro steps
        if mode == "c":     # carries: the block size whose arrivals compress best
            key = (-(s["ratio"] if s["tokens"] >= 50 else 0), -s["steps"])
        else:
            key = (-s["steps"], s["size"])
        if best is None or key < best[0]:
            best = (key, k, s)
    k = best[1]
    series = []
    for b in budgets[:-1]:
        s = summarize(run(machine, k, b, mode))
        series.append({k: s[k] for k in ("macro", "steps", "run_depth", "size", "scales", "lmax", "collapsed", "pscales", "profile", "tokens",
                                    "ratio", "maxdepth", "slope", "dhist")})
    last = best[2]
    series.append({k: last[k] for k in ("macro", "steps", "run_depth", "size", "scales", "lmax", "collapsed", "pscales", "profile", "tokens",
                                    "ratio", "maxdepth", "slope", "dhist")})
    return {"machine": machine, "K": k, "mode": mode, "series": series, "final": last, "class": classify(series)}


def classify(series):
    """levels: the number of scales keeps rising while the grammar grows slowly (a hierarchy that adds levels);
    flat: grammar and scales settle (fixed loops, counters with growing counts);
    irregular: the grammar grows almost as fast as the history (no reuse at large scales)."""
    a, b = series[0], series[-1]
    decades = max(1e-9, __import__("math").log10(max(b["macro"], 1) / max(a["macro"], 1)))
    growth = (b["size"] / max(a["size"], 1)) ** (1 / decades)       # grammar size factor per decade of history
    dscale = (b["scales"] - a["scales"]) / decades
    if growth >= 3:
        kind = "irregular"
    elif dscale >= 1 and b["lmax"] >= 4 * max(a["lmax"], 1):
        kind = "levels"
    elif growth <= 1.3 and dscale < 0.5:
        kind = "flat"
    else:
        kind = "mixed"
    return {"kind": kind, "size_growth_per_decade": round(growth, 3), "scales_per_decade": round(dscale, 3)}


def growth_per_level(chain):
    """Median ratio of lengths of successive levels (2 for a binary ruler, about 3 for a ternary one)."""
    lens = [lv["len"] for lv in chain if lv["len"] >= 2]
    r = sorted(b / a for a, b in zip(lens, lens[1:]))
    return round(r[len(r) // 2], 2) if r else None


def passes(res):
    """The screen used for the sweep of the open holdouts: arrivals compress at least 30 to 1, carry depths decay
    (log-slope below -0.2), at least five depths are each reached three times, the deepest carry went deeper as the
    history grew ten- to forty-fold, and the deepest carry stays inside the tape (below 63 items, the histogram's
    cap; a carry through the whole tape every time is a bouncer, not a counter)."""
    s = res["series"]; a, b = s[0], s[-1]
    lev = sum(1 for d, c in enumerate(b["dhist"]) if d >= 1 and c >= 3)
    return (b["ratio"] >= 30 and b["slope"] is not None and b["slope"] < -0.2 and lev >= 5
            and b["maxdepth"] > a["maxdepth"] and b["maxdepth"] < 63)


def show(res):
    print(res["machine"], "K =", res["K"], "tokens:", {"s": "sweeps", "c": "carries at the tape ends",
                                                      "m": "macro steps"}[res["mode"]])
    for s in res["series"]:
        print("  tokens %10d  steps %.3e  collapsed %9d  grammar %6d  run depth %3d  scales %3d  longest level %9d"
              "  reused scales %3d" % (s["macro"], s["steps"], s["collapsed"], s["size"], s["run_depth"], s["scales"],
                                      s["lmax"], s["pscales"]))
        print("     coverage by length 2^j:", " ".join("%g" % x for x in s["profile"]))
        if res["mode"] == "c":
            print("     arrivals %d  compression %.1f  max depth %d  log-slope %s  depths %s" % (
                s["tokens"], s["ratio"], s["maxdepth"], "%.2f" % s["slope"] if s["slope"] is not None else "-",
                " ".join(map(str, s["dhist"][:s["maxdepth"] + 1]))))
    f = res["final"]
    c = res["class"]
    print("  class: %s (grammar x%.2f per decade of history, %+.2f scales per decade)" % (c["kind"],
          c["size_growth_per_decade"], c["scales_per_decade"]))
    if res["mode"] == "c":
        print("  level screen:", "PASS" if passes(res) else "no", "  median length ratio between levels:",
              growth_per_level(f["chain"]))
    print("  stop:", f["stop"], " levels (rules covering half the history, one per scale, innermost first):")
    for lv in f["chain"]:
        print("    R%-6d uses %8d  len %10.0f  %s" % (lv["rule"], lv["uses"], lv["len"],
              ("run, exp " + lv["exp"] + " " + str(lv["first"])) if lv["run"] else "pair"))


def _sweep_one(m):
    try:
        r = analyse(m, "auto", (1e6, 1e7, 4e7), "c")
        r["final"]["chain"] = r["final"]["chain"][-8:]
        r["pass"] = passes(r)
        return json.dumps(r)
    except Exception as e:      # noqa: BLE001  (one bad machine must not stop the sweep)
        return json.dumps({"machine": m, "error": str(e)})


def sweep(listfile, out, procs=4):
    """Every machine of listfile (one per line), K = 1..8, budgets 1e6, 1e7, 4e7 macro steps; one JSON line per
    machine appended to out (machines already in out are skipped, so it resumes)."""
    from multiprocessing import Pool
    ms = [l.strip() for l in open(listfile) if l.strip()]
    done = set()
    if os.path.exists(out):
        done = {json.loads(l)["machine"] for l in open(out)}
    with Pool(procs) as p, open(out, "a") as f:
        for line in p.imap_unordered(_sweep_one, [m for m in ms if m not in done]):
            f.write(line + "\n"); f.flush()


def main(argv):
    if not argv:
        print(__doc__); return 1
    if argv[0] == "--sweep":
        sweep(argv[1], argv[2]); return 0
    machine, K, budgets, js, mode = argv[0], "auto", (1e5, 1e6, 1e7), False, "c"
    rest = argv[1:]
    while rest:
        a = rest.pop(0)
        if a == "--budgets":
            budgets = tuple(float(x) for x in rest.pop(0).split(","))
        elif a == "--sweeps":
            mode = "s"
        elif a == "--macro":
            mode = "m"
        elif a == "--json":
            js = True
        else:
            K = a
    res = analyse(machine, K, budgets, mode)
    if js:
        print(json.dumps(res))
    else:
        show(res)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
