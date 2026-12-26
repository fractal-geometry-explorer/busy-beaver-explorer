#!/usr/bin/env python3
"""Negative-results matrix: machine x technique x outcome for every BB(6) holdout of the 608 list.

Reads the sweep logs committed in this repository and the extracts/ written by extract.py (for logs kept in the
project's shared folder), and writes
  pages/holdouts/negative-results.json   {techniques: [...], machines: {M: {status, r: {tech_id: [class, detail]}}}}
  pages/holdouts/negative-results.html   (static page that loads the JSON; filter by machine, technique, class)

Usage: python3 holdouts/negative_results/build.py

Outcome classes
  closed     the technique decided the machine
  nothing    ran to the end of its stated search space and found no proof (a real negative for that space)
  halt       the abstraction reached a halting configuration at every setting tried (fails for that shape)
  limit      stopped at a time or size budget before either outcome (inconclusive, larger budgets may help)
  depth      simulation or acceleration only: no halt up to the stated number of steps (no proof attempted)
  candidate  a screen flagged the machine as worth a closer look (not a proof)
A technique with no entry for a machine was not run on it."""
import csv, glob, json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(HERE)
REPO = os.path.dirname(HOLD)
FU = os.path.join(HOLD, "recent-proofs", "followup")
OUTD = os.path.join(REPO, "pages", "holdouts")
GH = "https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/"

TECH = []  # filled by @tech


def tech(id, name, family, date, scope, doc, params):
    def deco(fn):
        TECH.append(dict(id=id, name=name, family=family, date=date, scope=scope, doc=doc, params=params, fn=fn))
        return fn
    return deco


def tsv(path):
    with open(path) as f:
        rows = list(csv.reader(f, delimiter="\t"))
    return rows[0], rows[1:]


def lg(x):
    try:
        return f"10^{float(x):.1f}"
    except ValueError:
        return str(x)


def machines():
    ms = [l.split()[-1] for l in open(os.path.join(HOLD, "..", "holdouts", "BB6_holdouts_465.txt")) if l.strip()]
    p608 = "/mnt/project-files/BB6_holdouts_608.txt"
    src = os.path.join(HERE, "BB6_holdouts_608.txt")
    if os.path.exists(p608):
        with open(p608) as f, open(src, "w") as g:
            g.write(f.read())
    ms608 = [l.split()[-1] for l in open(src) if l.strip()]
    status = {}
    for p in glob.glob(os.path.join(HOLD, "*", "status.json")) + glob.glob(os.path.join(REPO, "bb6-*", "status.json")):
        d = json.load(open(p))
        m = d.get("machine") or os.path.basename(os.path.dirname(p))
        status[m] = d.get("decision") or "open"
    on_list = set(ms)
    return {m: {"status": status.get(m, "open"), "on_list": m in on_list} for m in ms608}


def extract(name):
    out = {}
    p = os.path.join(HERE, "extracts", name + ".tsv")
    for line in open(p):
        t = line.rstrip("\n").split("\t")
        if len(t) == 3:
            out[t[0]] = (t[1], t[2])
    return out


# ---------------------------------------------------------------- standard deciders
DR = os.path.join(HOLD, "deciders_rerun", "results.json")


def _dr():
    return json.load(open(DR))["results"]


@tech("cycler-2e9", "Cyclers and translated cyclers (2e9)", "standard deciders", "2026-11-21",
      "257 unfamilied holdouts", "holdouts/deciders_rerun/README.md",
      "tools/c/tcyc.c, 2e9 steps, record compared with last 4,000 on its side")
def _(M):
    return {r["machine"]: ("nothing", r["cycler"]) for r in _dr()}


@tech("cycler-1e13", "Late translated cyclers (to 1e13)", "standard deciders", "2026-12-02",
      "open holdouts (497)", "holdouts/recent-proofs/late-cycler-sweep/README.md",
      "sweep.cpp, run-length macro simulation, K=12; 418 machines to 1e13, 79 log-width counters to 1e12")
def _(M):
    out = {}
    d = os.path.join(HOLD, "recent-proofs", "late-cycler-sweep")
    for line in open(os.path.join(d, "results_1e13.tsv")):
        t = line.split("\t")
        if len(t) < 4:
            continue
        steps = re.search(r"steps=(\d+)", line)
        n = int(steps.group(1)) if steps else 0
        if t[2] == "TC":
            out[t[0]] = ("closed", "translated cycler found")
        else:
            out[t[0]] = ("nothing", f"no cycle or translated cycle to {n:.2e} steps")
    for line in open(os.path.join(d, "lowtier.tsv")):
        t = line.split("\t")
        if len(t) >= 2 and t[0] not in out:
            out[t[0]] = ("nothing", f"no cycle or translated cycle to {int(t[1]):.2e} steps")
    return out


@tech("backward", "Backward reasoning", "standard deciders", "2026-11-24",
      "257 unfamilied holdouts", "holdouts/deciders_rerun/README.md",
      "tools/c/bkr.c, bkr2.cpp: depth 3,000 (20,000 for 8), 2e8 nodes")
def _(M):
    return {r["machine"]: ("nothing", r["backward"]) for r in _dr()}


@tech("ngramcps", "n-gram CPS", "standard deciders", "2026-11-21",
      "257 unfamilied holdouts", "holdouts/deciders_rerun/README.md",
      "plain to 30 cells/side; history 1,2,3 to 20,15,11; LRU to 11; asymmetric 1..12 x 16; 8e6 configs or 40 s")
def _(M):
    out = {}
    for r in _dr():
        ng = r["ngramcps"]
        stopped = [k for k, v in ng.items() if v.get("stopped_at")]
        plain = ng.get("plain", {}).get("halt_reached_up_to")
        det = f"halt reached in every mode (plain up to width {plain})"
        if stopped:
            det += f"; budget hit in {len(stopped)} modes"
        out[r["machine"]] = ("halt", det)
    return out


@tech("repwl", "RepWL", "standard deciders", "2026-11-21",
      "257 unfamilied holdouts", "holdouts/deciders_rerun/README.md",
      "block length 1..48, threshold 2..4, 300,000 configurations")
def _(M):
    out = {}
    for r in _dr():
        w = r["repwl"]
        out[r["machine"]] = ("closed" if w["decided"] else "limit",
                             f"{w['runs']} runs: {w['halt_reached']} reached a halt, {w['budget']} hit the budget")
    return out


@tech("far-mxdys", "FAR (mxdys action lists)", "standard deciders", "2026-11",
      "all 608", "/mnt/project-files/far-rerun/driver.py (project folder)",
      "mxdys's TM/FAR main.exe, default + extended action lists in random order per machine")
def _(M):
    return extract("far_rerun")


# ---------------------------------------------------------------- closed tape languages
@tech("satctl", "SAT closed tape language (two DFAs / NFAs)", "closed languages", "2026-11-16",
      "558 open holdouts", "notes/satnote.md (project folder); tools/py/satctl.py",
      "n states per side, all states reachable; 240 s per DFA size, 150 s per NFA size")
def _(M):
    out = {}
    for m, v in json.load(open(os.path.join(HOLD, "satctl.json")))["results"].items():
        det = f"no DFA pair with <= {v['dfa_unsat']} states per side, no NFA pair with <= {v['nfa_unsat']}"
        to = [f"{k.split('_')[0].upper()} timeout at {v[k]}" for k in ("dfa_timeout", "nfa_timeout") if k in v]
        if to:
            det += " (" + ", ".join(to) + ")"
        out[m] = ("nothing", det)
    return out


@tech("tokfar", "Token-tape FAR (cells, zr, or, rle tokenizers)", "closed languages", "2026-12-04",
      "the 494 holdouts open on 4 Dec", "notes/tokfar-20261204.md (project folder); tools/far/tokfar.cpp",
      "window automata k<=14 (cells), <=8 (zr/or), <=6 (rle), counts mod 1,2,3,4,6, both sides; lazy DFS 20k nodes")
def _(M):
    # The note reports one outcome for every open machine (no per-machine log): no closure anywhere.
    return {m: ("nothing", "no closure by window automata or DFS over token DFAs with 3-5 states")
            for m, v in M.items() if v["status"] == "open"}


@tech("contractsat", "Contract SAT (half-tape tables)", "closed languages", "2026-11",
      "501 open holdouts, both directions", "holdouts/recent-proofs/followup/contract-sat.md",
      "8 classes over raw cells, exact window of 12 cells at the other end")
def _(M):
    return extract("contractsat")


@tech("nerodefar", "FAR with an automaton learned from halting behaviour", "closed languages", "2026-12-24",
      "all 608, both directions", "tools/c/nerodefar.cpp",
      "test words of 2 to 8 cells (to 13 on 16 machines), 600 steps, 1,500 classes; + = class limit reached")
def _(M):
    return extract("nerodefar")


@tech("token-grammar", "Token grammar closure", "closed languages", "2026-11",
      "501 open holdouts", "holdouts/recent-proofs/followup/token-grammar.md",
      "12 grammar settings per machine")
def _(M):
    h, rows = tsv(os.path.join(FU, "token-grammar-sweep.tsv"))
    out = {}
    for r in rows:
        d = dict(zip(h, r))
        n = {k: int(d[k]) for k in ("halt_reachable", "out_of_time", "hung", "no_seed", "closed")}
        if n["closed"]:
            out[d["machine"]] = ("closed", f"{n['closed']} settings closed")
        else:
            parts = [f"{v} {k.replace('_', ' ')}" for k, v in n.items() if v]
            cls = "halt" if n["halt_reachable"] and not (n["out_of_time"] or n["hung"]) else "limit"
            out[d["machine"]] = (cls, ", ".join(parts) or "no setting ran")
    return out


@tech("modrle", "Remainder shields (modrle 1-3)", "closed languages", "2026-12-04",
      "all 608", "/mnt/project-files/remainder-shields/RESULTS.md (project folder)",
      "run-length tapes, T 1-6, K 1-6, M up to 24, weights mod W <= 12; neighbour-pair tails in modrle3")
def _(M):
    return extract("modrle")


@tech("hand-abstractions", "Machine-specific abstractions (by hand)", "closed languages", "2026-12-04",
      "single machines", "holdouts/1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/README.md",
      "invariants designed for one machine; one row per machine, families listed in the detail")
def _(M):
    return extract("hand-abstractions")


@tech("return-shape", "Return-shape (PR 42 proof shape)", "closed languages", "2026-11-27",
      "501 open holdouts, both sides", "holdouts/recent-proofs/followup/return-shape.md",
      "run-grammar candidates L1-2, J1-2, j0-2 per side")
def _(M):
    out = {}
    for line in open(os.path.join(FU, "return-shape-sweep.txt")):
        t = line.split()
        if len(t) < 3:
            continue
        e = out.setdefault(t[0], {"few": 0, "fail": 0, "ok": 0, "other": 0})
        if "few end turns" in line:
            e["few"] += 1
        elif "FAIL halt" in line:
            e["fail"] += 1
        elif " OK" in line or "PROVED" in line:
            e["ok"] += 1
        else:
            e["other"] += 1
    res = {}
    for m, e in out.items():
        if e["ok"]:
            res[m] = ("closed", f"{e['ok']} candidates closed")
        elif e["fail"]:
            res[m] = ("halt", f"{e['fail']} candidates reach a halt" + (f", {e['few']} sides with too few end turns" if e["few"] else ""))
        else:
            res[m] = ("limit", f"not applicable: too few end turns on {e['few']} sides" if e["few"] else "no candidate")
    return res


# ---------------------------------------------------------------- structural screens
@tech("globcycle", "Whole-tape translated cycles (block model)", "structural screens", "2026-12-04",
      "494 undecided holdouts", "holdouts/recent-proofs/followup/globcycle.md",
      "run-length block model, block sizes K 1..4, samples at turns and edges")
def _(M):
    h, rows = tsv(os.path.join(FU, "globcycle-sweep.tsv"))
    out = {}
    for r in rows:
        d = dict(zip(h, r))
        e = out.setdefault(d["machine"], {"K": [], "hit": None})
        e["K"].append(d["K"])
        if d["verdict"].startswith("global translated cycle"):
            e["hit"] = d["verdict"]
    return {m: ("closed", e["hit"]) if e["hit"] else
            ("nothing", "no whole-tape translated cycle, K in {" + ",".join(sorted(set(e["K"]))) + "}")
            for m, e in out.items()}


@tech("iqs", "Iterated quick simulation (omega rules)", "structural screens", "2026-12-01",
      "all 608", "holdouts/recent-proofs/followup/iterated-quick-sim.md",
      "50,000 loops or 8 s per machine")
def _(M):
    h, rows = tsv(os.path.join(FU, "iqs-sweep.tsv"))
    out = {}
    for r in rows:
        d = dict(zip(h, r))
        if d["status"] == "UNDEFINED":
            # IQS reports an undefined (halting) transition: a false halt of its abstraction, see the .md
            out[d["machine"]] = ("halt", f"false halt: undefined transition after {d['loops']} loops")
        else:
            out[d["machine"]] = ("limit", f"{d['status']} after {d['loops']} loops, {d['omega_rules']} omega rules")
    return out


@tech("xseq", "Crossing-sequence screen", "structural screens", "2026-12-03",
      "all 608, both sides", "notes/xseq-screen-608-20261203.txt (project folder); tools/c/xseq.c",
      "per-epoch crossing sequences over 1e8 steps; d2 = distinct sequences in the second half")
def _(M):
    return extract("xseq")


@tech("zonelaw", "Zone number law (S16 style)", "structural screens", "2026-12-05",
      "14 open Spaghetti machines, both ends", "holdouts/SPAGHETTI_CROSSINGS.md; tools/py/zonelaw/zonelaw.py",
      "affine laws p/q <= 16 between consecutive end visits, fixed codes k <= 6 and run-length codes, 3e8 steps")
def _(M):
    return extract("zonelaw")


@tech("armc-big", "ARMC FAR generator, larger sizes", "closed languages", "2026-12-07",
      "the 496 undecided holdouts", "notes/armc-big-open-20261207.md (project folder); tools/far/armc.cpp",
      "K=0 with D up to 20 unmirrored, then K=4 with D up to 20 mirrored; 300 s, state cap 3e6, 300 seed configurations")
def _(M):
    # halt = both configurations stopped at halt-cut (the abstraction admits a configuration that halts)
    return extract("armc_big")


@tech("closedjump", "Closed blockjump jumps (closedjump)", "closed languages", "2026-12-06",
      "all 608 from blank tape; jump ends of the blockjump sweep", "tools/py/closedjump/README.md",
      "hubs of 1-17 cells, uniform and per-level widths, 1e3 to 4e6 steps; failure counts from hubs 1-7, widths 1-12 at 1e6")
def _(M):
    return extract("closedjump")


@tech("morphic", "Morphic tapes (substitution search)", "structural screens", "2026-12-06",
      "the 491 open holdouts; 47 widened", "tools/morphic/README.md",
      "record-moment snapshots to 2e9 steps or 4,000 cells; widened pass: blocks up to 4 cells, every offset, both directions")
def _(M):
    return extract("morphic")


@tech("cafit", "Cellular-automaton fits of the bulk", "structural screens", "2026-12-05",
      "22 open bouncers and bells", "tools/cafit/cafit.py",
      "local rules on cells at each round trip, forwards and backwards in time, radius up to 10, 3e7 steps")
def _(M):
    out = {}
    for line in open(os.path.join(REPO, "tools", "cafit", "results-20261205.jsonl")):
        d = json.loads(line)
        e = out.setdefault(d["machine"], [])
        for f in d.get("fits") or []:
            e.append(f"{d['side']} side: radius {f['R']} {f['direction']} rule" + (" (linear)" if f.get("affine") else ""))
    # A fit is a rule for the bulk only; halting is decided at the ends, so a fit is a lead, not a proof.
    return {m: ("candidate", "bulk fits a fixed local rule (" + "; ".join(sorted(set(v))) + "); the ends stay open")
            if v else ("nothing", "no fixed local rule up to radius 10") for m, v in out.items()}


@tech("hpre", "Halting preimages of Lean maps (exact, widened)", "reduced maps", "2026-12-04",
      "31 Lean-proved counter maps", "tools/hpre/README.md",
      "exact k-step halting set with isl until fixpoint, 4,000 pieces or 130 s; translation widening; 39 residue-cell settings")
def _(M):
    out = {}
    for m, d in json.load(open(os.path.join(REPO, "tools", "hpre", "summary.json"))).items():
        ex = d.get("exact", {})
        k = ex.get("k")
        out[m] = ("limit", f"halting set still growing at k={k} ({d.get('growth_class', '?')}, "
                           f"x{d.get('growth_per_step', 0):.2f} per step); widened set does not close; "
                           f"residue cells meet the halt in {d.get('residue_cells', {}).get('meets', '?')} of 39 settings")
    return out


@tech("hpre-absfix", "Residue invariants of Lean maps (absfix)", "reduced maps", "2026-12-06",
      "37 Lean halts-iff maps", "tools/hpre/README.md",
      "each count exact below T, mod M above (M up to 2^16), reachable Presburger sets forwards and backwards")
def _(M):
    out = {}
    for m, d in json.load(open(os.path.join(REPO, "tools", "hpre", "modscreen.json"))).items():
        n, meet, to = d["grid_runs"], d["meets"], d["timeouts"]
        txt = (f"{meet} of {n} abstractions reach the halt, {to} time out, none closes; "
               f"largest modulus still reaching the halt {d.get('largest_modulus_meeting_halt')}")
        out[m] = ("closed", f"{d['closed']} abstractions close") if d["closed"] else \
            ("halt" if meet + to + d.get("errors", 0) >= n and meet > to else "limit", txt)
    return out


# ---------------------------------------------------------------- acceleration (depth only)
def _depth_tsv(name, col, status_col=None, extra=None):
    h, rows = tsv(os.path.join(FU, name))
    out = {}
    for r in rows:
        d = dict(zip(h, r))
        v = d.get(col, "")
        if not v:
            continue
        st = d.get(status_col, "open") if status_col else "open"
        det = f"no halt to {lg(v)} steps"
        if st not in ("open", "-", ""):
            det += f" ({st})"
        if extra:
            det += extra(d)
        out[d["machine"]] = ("closed" if st == "halt" else "depth", det)
    return out


@tech("blockjump", "blockjump (block-cycle accelerator)", "acceleration (depth only)", "2026-12-06",
      "the 495 open holdouts", "tools/py/blockjump/SWEEP.md",
      "120 s from blank tape (hard stop 200 s), every assumed return checked")
def _(M):
    h, rows = tsv(os.path.join(REPO, "tools", "py", "blockjump", "sweep.tsv"))
    out = {}
    for r in rows:
        d = dict(zip(h, r))
        j = f", {d['jumps']} jumps" if d["jumps"] != "0" else ", no jump"
        out[d["machine"]] = ("depth", f"no halt to 10^{float(d['log10_steps']):.1f} steps{j}"
                             + ("" if d["end"] == "ok" else f" ({d['end']})"))
    return out


@tech("rleaccel-cpp", "rleaccel.cpp (run-length accelerator)", "acceleration (depth only)", "2026-12-02",
      "all 608", "holdouts/recent-proofs/followup/rleaccel-cpp-sweep.tsv",
      "15 s per machine (240 s for 59)")
def _(M):
    a = _depth_tsv("rleaccel-cpp-sweep.tsv", "log10_steps_15s", "status_15s")
    b = _depth_tsv("rleaccel-cpp-sweep.tsv", "log10_steps_240s", "status_240s")
    a.update(b)
    return a


@tech("rleaccel-auto", "rleaccel auto mode (schedule search)", "acceleration (depth only)", "2026-11",
      "all 608", "holdouts/recent-proofs/followup/auto-mode.md", "automatic block-size schedule")
def _(M):
    return _depth_tsv("auto-sweep.tsv", "log10_steps", "result")


@tech("backsymbol", "rleaccel with back symbol", "acceleration (depth only)", "2026-12-02",
      "all 608", "holdouts/recent-proofs/followup/backsymbol-sweep.tsv", "30 s per machine")
def _(M):
    return _depth_tsv("backsymbol-sweep.tsv", "log10_steps", "status")


@tech("affine", "Affine rules", "acceleration (depth only)", "2026-11",
      "all 608", "holdouts/recent-proofs/followup/affine-rules.md", "modes exp and all")
def _(M):
    return _depth_tsv("affine-sweep.tsv", "log10_steps", None,
                      lambda d: f", {d['affine_rules']} affine rules" if d.get("affine_rules", "0") != "0" else "")


@tech("collatz-rules", "Collatz-type rules", "acceleration (depth only)", "2026-11",
      "69 machines", "holdouts/recent-proofs/followup/collatz-rules.md", "30 s with and without the rules")
def _(M):
    return _depth_tsv("collatz-rules.tsv", "log10_steps_30s_with", None,
                      lambda d: f", {d['collatz_rules']} rules, {d['mismatches']} mismatches")


@tech("order-splits", "Order splits", "acceleration (depth only)", "2026-11",
      "63 machines", "holdouts/recent-proofs/followup/order-splits.md", "")
def _(M):
    return _depth_tsv("order-splits.tsv", "log10_steps_with_order_splits")


@tech("direct-1e12", "Direct run to 10^12 steps (byte blocks)", "acceleration (depth only)", "2026-12-24",
      "the least-touched machines with no deeper run", "holdouts/least-touched-audit/README.md",
      "tools/c/bytesim.c, exact step count")
def _(M):
    return _depth_tsv(os.path.join(HOLD, "least-touched-audit", "depth-1e12.tsv"), "log10_steps", "result")


@tech("rsim-checked", "Checked recursive simulation (deepest)", "acceleration (depth only)", "2026-12",
      "128 machines", "holdouts/recent-proofs/followup/rsim-checked-deep.md", "30 s; 600 s for the deepest 69")
def _(M):
    out = _depth_tsv("rsim-checked-sweep.tsv", "rsim_log10_steps_30s")
    h, rows = tsv(os.path.join(FU, "rsim-checked-deep-600s.tsv"))
    for r in rows:
        d = dict(zip(h, r))
        if d.get("new_E"):
            out[d["machine"]] = ("depth", f"no halt to 10^{d['new_E']} steps (600 s, checked: {d['check_ok']})")
    return out


@tech("accel-claim", "Deepest recorded no-halt claim", "acceleration (depth only)", "2026-12",
      "machines in accel_runs.json", "holdouts/accel_runs.json", "best run over all accelerators")
def _(M):
    out = {}
    for r in json.load(open(os.path.join(HOLD, "accel_runs.json")))["runs"]:
        m, v = r["machine"], r.get("log10")
        if v is None:
            continue
        if m not in out or v > out[m][0]:
            out[m] = (v, r.get("tool", ""))
    return {m: ("depth", f"no halt to 10^{v:.1f} steps ({t})") for m, (v, t) in out.items()}


# ---------------------------------------------------------------- build
def main():
    M = machines()
    techs = []
    fams = list(dict.fromkeys(t["family"] for t in TECH))  # keep each family's columns together on the page
    for t in sorted(TECH, key=lambda t: fams.index(t["family"])):
        res = t["fn"](M)
        n = 0
        for m, (cls, det) in res.items():
            if m in M:
                M[m].setdefault("r", {})[t["id"]] = [cls, det]
                n += 1
        counts = {}
        for m in M:
            c = M[m].get("r", {}).get(t["id"], ["not run"])[0]
            counts[c] = counts.get(c, 0) + 1
        techs.append({k: v for k, v in t.items() if k != "fn"} | {"rows": n, "counts": counts,
                     "doc_url": GH + t["doc"] if not t["doc"].startswith(("/", "notes/")) else None})
    for m in M:
        M[m].setdefault("r", {})
    data = {"about": __doc__.split("\n\n", 1)[1], "techniques": techs, "machines": M}
    os.makedirs(OUTD, exist_ok=True)
    with open(os.path.join(OUTD, "negative-results.json"), "w") as f:
        json.dump(data, f, separators=(",", ":"), sort_keys=True)
    tpl = open(os.path.join(HERE, "page.html")).read()
    with open(os.path.join(OUTD, "negative-results.html"), "w") as f:
        f.write(tpl)
    for t in techs:
        print(f"{t['id']:15s} {t['rows']:4d}  {t['counts']}")


if __name__ == "__main__":
    main()
