#!/usr/bin/env python3
"""Which orbit hunts are worth running?  (brainstorm item 24, 23 December 2026)

For every machine of the 56 orbit entries of holdouts/one_lemma_away.json this works out, under the machine's own
random model (the `halting_odds` row of its status.json), the chance of a halt within one CPU-week of one core and the
median CPU time to a halt, from the depth already reached and the measured speed of the fastest engine.

    python3 tools/halting-odds/hunt_value.py          # writes holdouts/HUNT_VALUE.md and holdouts/hunt_value.json
    python3 tools/halting-odds/hunt_value.py --check  # fails if the two files are not up to date

Everything here is a heuristic: a ranking of where to spend compute, never a result about a machine.

Models
  log    expected hits grow by r per tenfold of the event count N (hazard r / (N ln 10) per event).
         One CPU-week at v events per second takes N to N + v*W and adds r * log10(1 + v*W/N).
  loglog the F10 list map: expected hits per doubling of the record count are 1/(n + 3) at 2^n records.
  const  a fixed hazard h per event.
The speeds are those of finished longrun jobs (records in /mnt/project-files/jobs/<job>/chunks, one core each), or
of a timed run where noted.  `missed` is the number of hits the same model expected in the stretch already run.
"""
import json, math, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HOLD = os.path.join(ROOT, "holdouts")
WEEK = 7 * 86400.0
ASOF = "23 December 2026"

# Hand-set rows: machines whose model gives a chance worth computing.
#   model, r (per tenfold of events) or h (per event), N events done, unit, v events per second, missed, needs, basis
HUNT = {
 "1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---": dict(
    model="log", r=0.27, N=1.0e13, unit="walls", v=3.5e7, missed=3.6,
    needs="m = 3b + 1 at a sweep start",
    basis="job halt-hunt (fastlr): 9*10^12 walls in 260,258 s; 0.27 hits per tenfold of size, size proportional to "
          "walls; README: 3.6 hits expected so far, and no near miss within 2 in the last 2.8 decades (2.3 expected)"),
 "1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE": dict(
    model="log", r=0.26, N=2.0e14, unit="rules", v=6.0e8, missed=4.0,
    needs="B(x, 2x + 1), the exact middle of a tent map",
    basis="job halt-hunt: 1.8*10^14 rules in 288,913 s; README: 0.26 hits per tenfold of x, x proportional to the "
          "rule count; 3.9 expected by 6*10^13 rules"),
 "1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA": dict(
    model="loglog", N=1.507e12, unit="records", v=2.48e7, missed=2.8, shared="F10 list map",
    needs="a wall chain that starts at a power of two",
    basis="job F10-listmap-hunt (f10hunt): 1.64*10^11 records per 6,617 s chunk; status row: 1/(n + 3) expected "
          "hits per doubling at 2^n records, 2.66 expected to 2^34"),
 "1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA": dict(
    model="loglog", N=1.507e12, unit="records", v=2.48e7, missed=2.8, shared="F10 list map",
    needs="a wall chain that starts at a power of two",
    basis="same orbit as 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA: one hunt decides both"),
 "1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF": dict(
    model="log", r=0.015, rlo=0.0075, rhi=0.025, N=5.0e12, unit="steps", v=3.4e9, missed=0.19,
    needs="a broken parity next to a gap (F on a run of 3, or E on a run of 2)",
    basis="c/macro.c timed on 23 December: 3.4*10^9 machine steps per second, tape 110 cells longer per tenfold; "
          "status row: 0.05 coincidences per tenfold, each halting with chance 0.15 to 0.5; run here to 5*10^12 steps"),
 "1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD": dict(
    model="log", r=0.24, N=1.5e14, unit="passes", v=1.0e8, missed=3.5,
    needs="a zigzag start on a halting row (x lands on 3/4 to the cell)",
    basis="job halt-hunt-4 (crun): 9.8*10^13 passes in 969,393 s; README: 0.24 hits per tenfold of passes, 3.2 "
          "expected by 6*10^12 passes. A thread of its own has this hunt"),
 "1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC": dict(
    model="log", r=0.06, N=1.0e14, unit="map steps", v=2.2e8, missed=0.64,
    needs="a wall chain that starts at a power of two",
    basis="job halving-map-hunt (hvrun): 10^14 map steps in 447,656 s; status row: 0.026 per e-fold of the tape"),
 "1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA": dict(
    model="log", r=0.08, N=2.0e14, unit="applications", v=2.16e8, missed=0.92,
    needs="a last block of 2^k - 1 ones at the right end",
    basis="job blockhalving-100x (blk): 1.98*10^14 applications in 916,833 s; status row: 8% per tenfold"),
 "1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF": dict(
    model="log", r=0.033, N=1.76e13, unit="events", v=4.2e7, missed=0.44,
    needs="two small blocks meeting at the left end",
    basis="job eventmap-2p44 (em44): 6.7*10^12 events in 158,500 s; status row: 0.01 per doubling (low confidence)"),
 "1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB": dict(
    model="log", r=0.03, N=1.0e14, unit="applications", v=1.77e8, missed=0.31,
    needs="a lone left block of 3(2^m - 1) ones",
    basis="job blockhalving-100x (blk): 9.9*10^13 applications in 559,355 s; status row: 3% per tenfold"),
 "1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB": dict(
    model="log", r=0.03, N=1.0e14, unit="applications", v=1.77e8, missed=0.31,
    needs="a lone left block of 3(2^m - 1) ones",
    basis="same engine and model as 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB"),
 "1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE": dict(
    model="log", r=3e-4, rlo=1e-4, rhi=1e-3, N=1.0e16, unit="steps", v=1.5e12, missed=0.005,
    needs="a frozen 2 0 passing two more stages",
    basis="job particle-model-1e17 (pmc): 7.9*10^15 steps in 5,360 s, taken as constant; status row: 1e-4 to 1e-3 "
          "per tenfold of steps"),
 "1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD": dict(
    model="const", h=1e-15, N=4.3e9, unit="rounds", v=1.0e6, missed=4e-6, slowing=True,
    needs="a halting tail of the 4/3 round map",
    basis="README: 2^32 rounds in 65 minutes (and slower as the numbers grow, so v is an upper bound); 10^-15 per round"),
 "1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---": dict(
    model="const", h=1.19e-38, N=3e8, unit="phases", v=5e5, missed=4e-30, shared="phase map phiG",
    needs="a halting tail, 108 prescribed residues away",
    basis="job phiG-deep: 3*10^8 phases in 606 s; hazard 1.19*10^-38 per phase"),
}
for _m in ("1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA", "1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---",
           "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---"):
    HUNT[_m] = dict(HUNT["1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---"])

# Machines whose naive model has already failed: no number is given.
REFUTED = {
 "1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---":
    "The naive model (a past-end carry is a power of two with chance 1/(c ln 2), about one hit per tenfold of map "
    "steps) expected about 12 hits in the 2.45*10^12 map steps of job cascade-map-1e13 (7.7*10^7 per second) and none "
    "came: chance e^-12. The odd parts of the carries cluster, so the model is wrong, not unlucky. A week would add "
    "1.3 decades; what it is worth is unknown until the clustering is understood.",
}

# The 19 maps of the background queue (job orbit-board-huntq, state of 23 December 00:39 UTC).
HUNTQ = """1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE
1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA
1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB--- 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE
1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA
1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE
1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC
1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD
1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA
1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA
1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA""".split()


def week_hits(d, r=None):
    if d["model"] == "log":
        return (d["r"] if r is None else r) * math.log10(1 + d["v"] * WEEK / d["N"])
    if d["model"] == "loglog":
        n0 = math.log2(d["N"]); n1 = math.log2(d["N"] + d["v"] * WEEK)
        return math.log((n1 + 3) / (n0 + 3))
    return d["h"] * d["v"] * WEEK


def median_seconds(d):
    """CPU seconds from now until the model's chance of a halt reaches one half (None: beyond 10^300 s)."""
    ln2 = math.log(2)
    try:
        if d["model"] == "log":
            e = ln2 / d["r"]
            if e > 300: return None
            return d["N"] * (10 ** e - 1) / d["v"]
        if d["model"] == "loglog":
            n0 = math.log2(d["N"]); n1 = 2 * (n0 + 3) - 3
            if n1 > 900: return None
            return (2 ** n1 - d["N"]) / d["v"]
        return ln2 / d["h"] / d["v"]
    except OverflowError:
        return None


def fmt_time(s):
    if s == "slowing": return "out of reach (the numbers grow)"
    if s is None: return "beyond 10^300 years"
    y = s / (365.25 * 86400)
    if s < 3 * WEEK: return "%.1f CPU-weeks" % (s / WEEK)
    if y < 1: return "%.0f CPU-weeks" % (s / WEEK)
    if y < 100: return "%.0f CPU-years" % y if y >= 10 else "%.1f CPU-years" % y
    return "10^%d CPU-years" % round(math.log10(y))


def fmt_p(p):
    if p >= 0.0995: return "%.0f%%" % (100 * p)
    if p >= 0.00095: return "%.1f%%" % (100 * p)
    e = math.floor(math.log10(p)); return "%.0f·10^%d" % (p / 10 ** e, e)


def fmt_exp(l):
    """10^l for a negative log10 l, with thousands separators for whole exponents."""
    return "10^%s" % (("-{:,}".format(int(round(-l)))) if abs(l - round(l)) < 1e-9 else "%g" % l)


def fmt_r(r):
    return ("%g" % r) if r >= 1e-3 else fmt_p(r)


def fmt_n(x):
    e = math.floor(math.log10(x)); m = x / 10 ** e
    return ("10^%d" % e) if abs(m - 1) < 0.005 else ("%.3g·10^%d" % (m, e))


def bt(m): return "`%s`" % m


def build():
    board = json.load(open(os.path.join(HOLD, "one_lemma_away.json")))
    entries = [e for e in board["entries"] if e["tier"] == "orbit"]
    rows = []
    for k, e in enumerate(entries, 1):
        for m in e["machines"]:
            p = os.path.join(HOLD, m, "status.json")
            row = dict(entry=k, title=e["title"], machine=m)
            if not os.path.exists(p):
                row.update(cls="skip", why="no holdout folder and no odds row" + ("" if m.startswith("@") else
                           "; it has a top-level folder, and its condition, a growing number being a power of two, is of the negligible kind"))
                rows.append(row); continue
            s = json.load(open(p))
            if s.get("decision") not in (None, "open"):
                row.update(cls="skip", why="decided: " + str(s.get("decision"))); rows.append(row); continue
            h = s.get("halting_odds") or {}
            l = h.get("log10_p_ever"); ph = h.get("p_hunt") or ""
            if m in HUNT:
                d = HUNT[m]; H = week_hits(d)
                row.update(cls="hunt", week_hits=H, p_week=-math.expm1(-H),
                           median_s="slowing" if d.get("slowing") else median_seconds(d),
                           **{x: d[x] for x in d})
                if "rlo" in d:
                    row["p_week_range"] = [-math.expm1(-week_hits(d, d["rlo"])), -math.expm1(-week_hits(d, d["rhi"]))]
            elif m in REFUTED:
                row.update(cls="refuted", why=REFUTED[m])
            elif ph.startswith("none"):
                row.update(cls="coin", why=ph[5:].strip(), model=h.get("model", ""))
            elif l is not None and l <= -3:
                row.update(cls="negligible", log10_p_ever=l)
            elif l is None:
                row.update(cls="nomodel", outlook=h.get("outlook"), why=h.get("model", "")[:400])
            else:
                raise SystemExit("no rule for %s (log10 %r, %r)" % (m, l, ph))
            rows.append(row)
    return entries, rows


def render(entries, rows):
    hunts = [r for r in rows if r["cls"] == "hunt"]
    # one line per orbit: machines that share an orbit are decided by one hunt
    seen = {}; lines = []
    for r in sorted(hunts, key=lambda r: -r["p_week"]):
        key = r.get("shared") or r["machine"]
        if key in seen: seen[key]["machines"].append(r["machine"]); continue
        seen[key] = dict(r, machines=[r["machine"]]); lines.append(seen[key])
    real = [x for x in lines if x["p_week"] >= 1e-3]
    tiny = [x for x in lines if x["p_week"] < 1e-3]
    top4 = [x for x in real if "thread of its own" not in x["basis"]][:4]
    sum4 = sum(x["week_hits"] for x in top4)
    cnt = {c: sum(1 for r in rows if r["cls"] == c) for c in ("hunt", "refuted", "coin", "negligible", "nomodel", "skip")}
    o = []
    o.append("# Which orbit hunts are worth running? (%s)\n" % ASOF)
    o.append("Brainstorm item 24 of 23 December. For each of the 56 orbit entries of the [one-lemma-away board]"
             "(ONE_LEMMA_AWAY.md) (%d machines) this page asks what one more CPU-week of hunting is worth: the chance "
             "of a halt in that week under the machine's own random model, from the depth already reached and the "
             "measured speed of its fastest engine. It replaces `notes/halt-time-estimates-20261130.md`. Generated by "
             "[`tools/halting-odds/hunt_value.py`](../tools/halting-odds/hunt_value.py); numbers in "
             "[`hunt_value.json`](hunt_value.json). **Everything here is a heuristic about where to spend compute, "
             "not a result about any machine.**\n" % len(rows))
    best = real[0]
    o.append("## The answer\n")
    o.append("**No orbit hunt is expected to end within a CPU-week.** The shortest median wait is %s (%s), and it "
             "rests on a model that has already missed %.1f expected hits. Every model whose hazard is real falls "
             "like 1/N, so each week buys less than the one before.\n" % (fmt_time(best["median_s"]), bt(best["machines"][0]), best["missed"]))
    o.append("What a week can still buy is a chance. The four best hunts that no thread is running, one core each "
             "for a week, add %.2f expected halts: about a %.0f%% chance of at least one, if the models are right.\n"
             % (sum4, 100 * (1 - math.exp(-sum4))))
    o.append("| rank | machine | a halt needs | reached | speed (one core) | hits per tenfold | missed so far | halt in one CPU-week | median wait |")
    o.append("|---|---|---|---|---|---|---|---|---|")
    for i, x in enumerate(real, 1):
        ms = "<br>".join(bt(m) for m in x["machines"])
        if x["model"] == "loglog":
            n = math.log2(x["N"]); rr = "%.3f (falling: 1/(n+3) per doubling)" % (math.log2(10) / (n + 3))
        else:
            rr = fmt_r(x["r"]) + (" (%s to %s)" % (fmt_r(x["rlo"]), fmt_r(x["rhi"])) if "rlo" in x else "")
        pw = fmt_p(x["p_week"]) + (" (%s to %s)" % tuple(fmt_p(p) for p in x["p_week_range"]) if "p_week_range" in x else "")
        o.append("| %d | %s | %s | %s %s | %s per s | %s | %.1f | %s | %s |" % (
            i, ms, x["needs"], fmt_n(x["N"]), x["unit"], fmt_n(x["v"]), rr, x["missed"], pw, fmt_time(x["median_s"])))
    o.append("")
    o.append("How to read it. *Missed so far* is the number of hits the same model expected in the stretch already "
             "run, where none came. A model that has missed 3 or 4 is either unlucky (chance e^-3.6 = 3%) or wrong "
             "because an invariant nobody has found forbids the exact hit. Survivors of long hunts are selected for "
             "exactly this, so the three rows that have missed 3.5 or more deserve less trust than their percentage "
             "says, and the rows with a small *missed* (the token map of "
             "`1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` above all, which had only been run for six minutes) are "
             "the freshest bets. A second week on the same machine is worth about half the first.\n")
    o.append("### Recommendation\n")
    for i, x in enumerate(top4, 1):
        o.append("%d. %s: %s in a week." % (i, " and ".join(bt(m) for m in x["machines"]), fmt_p(x["p_week"])))
    o.append("")
    o.append("`1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` already has its own thread. Below these, a week is worth "
             "2% or less per machine. None of them needs a large checkpoint: the states are a few numbers or a short list.\n")
    o.append("### Real hazard, but a week is worth less than 0.1%\n")
    o.append("| machine | a halt needs | model | halt in one CPU-week | median wait |")
    o.append("|---|---|---|---|---|")
    for x in tiny:
        ms = "<br>".join(bt(m) for m in x["machines"])
        mod = ("%s per %s" % (fmt_p(x["h"]), x["unit"][:-1])) if x["model"] == "const" else "%s per tenfold of %s" % (fmt_r(x["r"]), x["unit"])
        o.append("| %s | %s | %s | %s | %s |" % (ms, x["needs"], mod, fmt_p(x["p_week"]), fmt_time(x["median_s"])))
    o.append("")
    o.append("### A model that has already failed\n")
    for r in rows:
        if r["cls"] == "refuted": o.append("- %s: %s" % (bt(r["machine"]), r["why"]))
    o.append("")
    o.append("## Coin machines: the next decision is out of reach (%d machines)\n" % cnt["coin"])
    o.append("These probably halt, a fixed chance at each decision point, but the next decision point is beyond any "
             "computation of the run itself. Only a way to get the deciding residue without the run (modular "
             "exponentiation, brainstorm item 25) could change that.\n")
    o.append("| machine | where the next decision is |")
    o.append("|---|---|")
    for r in rows:
        if r["cls"] == "coin": o.append("| %s | %s |" % (bt(r["machine"]), r["why"]))
    o.append("")
    neg = [r for r in rows if r["cls"] == "negligible"]
    o.append("## Negligible: the chance of ever halting is below one in a thousand (%d machines)\n" % len(neg))
    o.append("The chance of a halt in any week is at most the chance of ever halting from here, so the speed does "
             "not matter. Only a proof settles these.\n")
    o.append("| entry | machines | chance of ever halting, at most |")
    o.append("|---|---|---|")
    for k, e in enumerate(entries, 1):
        ms = [r for r in neg if r["entry"] == k]
        if ms:
            worst = max(r["log10_p_ever"] for r in ms)
            o.append("| %d. %s | %s | %s |" % (k, e["title"], "<br>".join(bt(r["machine"]) for r in ms), fmt_exp(worst)))
    o.append("")
    nm = [r for r in rows if r["cls"] == "nomodel"]
    o.append("## No model: cannot be ranked (%d machines)\n" % len(nm))
    o.append("No random model gives a hazard for these: the halting event is blocked in every run so far, or nobody "
             "has written down what a halt needs. A hunt here is a shot in the dark, and a model is the next step.\n")
    o.append("| entry | machines | outlook in the status row |")
    o.append("|---|---|---|")
    for k, e in enumerate(entries, 1):
        ms = [r for r in nm if r["entry"] == k]
        if ms:
            o.append("| %d. %s | %s | %s |" % (k, e["title"], "<br>".join(bt(r["machine"]) for r in ms),
                                              ", ".join(sorted(set(str(r["outlook"]) for r in ms)))))
    o.append("")
    sk = [r for r in rows if r["cls"] == "skip"]
    if sk:
        o.append("Not rated: " + "; ".join("%s (%s)" % (bt(r["machine"]) if not r["machine"].startswith("@") else "the F05 family plan of entry 11", r["why"]) for r in sk) + ".\n")
    by = {r["machine"]: r for r in rows}
    qc = {}
    for m in HUNTQ:
        c = by[m]["cls"] if m in by else "not on the board"
        if c == "hunt" and by[m]["p_week"] < 1e-3: c = "negligible"
        qc.setdefault(c, []).append(m)
    o.append("## What the background queue is hunting\n")
    o.append("The queue (job `orbit-board-huntq`, two cores at low priority) cycles through 19 maps. By the classes above: "
             + "; ".join("%d %s" % (len(v), {"hunt": "with a real chance", "coin": "coin machines whose next decision is out of reach",
                                              "negligible": "negligible", "nomodel": "without a model"}.get(c, c)) for c, v in sorted(qc.items(), key=lambda t: -len(t[1])))
             + ". The one with a real chance is `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`, and the queue's generic "
               "engine has it at x near 2·10^9, far behind the dedicated job (x near 4·10^13). So the queue as it "
               "stands has almost no chance of finding a halt; its two cores would do more on rows 1 to 4 above.\n")
    o.append("## Method\n")
    o.append("- **Log model.** Expected hits grow by r per tenfold of the event count N. A week at v events per "
             "second adds r·log10(1 + v·W/N), W = 604,800 s; the chance is 1 - exp(-that); the median wait is the "
             "time for the added hits to reach ln 2.")
    o.append("- **F10 list map.** Expected hits per doubling are 1/(n + 3) at 2^n records, so a stretch from 2^a to "
             "2^b adds ln((b + 3)/(a + 3)).")
    o.append("- **Constant hazard.** h per event: h·v·W.")
    o.append("- **Speeds** come from the chunk records of the finished longrun jobs (one core each) and were steady "
             "from the first chunk to the last; the token map was timed on 23 December. The engines' states are small, "
             "so the cost per event does not grow.")
    o.append("- **Rates r** are the machines' own `halting_odds` rows and READMEs, fitted to near-miss counts. They "
             "are the weakest input: mostly low confidence, and good to a factor of 2 at best.")
    o.append("- The vampire family, the recursion G of `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` beyond what fits "
             "on disk, and anything needing a larger server are left out by the standing limits.")
    o.append("")
    return "\n".join(o)


def main():
    entries, rows = build()
    md = render(entries, rows)
    js = json.dumps({"asof": ASOF, "week_s": WEEK, "rows": rows}, indent=1, ensure_ascii=False) + "\n"
    pm, pj = os.path.join(HOLD, "HUNT_VALUE.md"), os.path.join(HOLD, "hunt_value.json")
    if "--check" in sys.argv:
        ok = open(pm).read() == md and open(pj).read() == js
        print("up to date" if ok else "STALE"); sys.exit(0 if ok else 1)
    open(pm, "w").write(md); open(pj, "w").write(js)
    print("wrote", pm, "and", pj, "(%d machines)" % len(rows))


if __name__ == "__main__":
    main()
