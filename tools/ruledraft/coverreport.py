#!/usr/bin/env python3
"""Reports of the coverage pass (`cover.py`): one `COVERAGE.md` per machine folder, `holdouts/COVERAGE_PASS.md` and
`holdouts/coverage_pass.json`.

    python3 coverreport.py DIR [--lean LEAN.json]      DIR holds one <machine>.json per machine (cover.py --json)

LEAN.json maps a machine to {"ok": bool, "seconds": n}: the result of compiling its VisitRules.lean.
"""
import argparse
import glob
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, HERE)
import cover  # noqa: E402

SHOWN = 40   # uncovered visits listed per machine
HOW = {"batch": "batch", "window": "window", "open": "open", "observed tape": "observed tape", "leg": "leg",
       "iterated": "iterated"}


def num(n):
    return "{:,}".format(n)


def clip(s, n=150):
    return s if len(s) <= n else s[:n // 2] + " … " + s[-n // 2:]


def visits(n):
    return "1 visit" if n == 1 else "%s visits" % num(n)


def kind_of_open(u):
    """Why a pair stayed uncovered, in a few words."""
    c = u.get("chain")
    span = u["step1"] - u["step0"]
    if c and not c["inner"]:
        return "chain of %s to the other end, one of which is itself uncovered" % visits(c["links"] - 1)
    if c and c["inner"]:
        miss = [n for n, k in (("out", "leg_out"), ("back", "leg_back")) if not c[k]]
        return "chain of %s to the other end whose leg %s is not proved (an inner loop, or a proof over the size cap)" % (
            visits(c["links"] - 1), " and ".join(miss))
    why = " ".join(u["why"])
    if "time budget" in why:
        return "not tried (time budget)"
    if "no stop after" in why or "NeedSplit" in why or "tries exhausted" in why or "proof too long" in why:
        return ("inner loop: %s steps with no visit to either end in between; a block is worked off by a number of "
                "round trips that grows with it, which needs an iterated rule" % num(span))
    if "window too long" in why:
        return "too many blocks for one rule"
    return clip(why, 120) or "not proved"


def pw(steps):
    """1e9 -> '10^9', 5e9 -> '5 * 10^9'"""
    e = len(str(int(steps))) - 1
    k = int(steps) // 10 ** e
    return ("10^%d" % e) if int(steps) == 10 ** e else ("%d * 10^%d" % (k, e)) if int(steps) == k * 10 ** e else num(int(steps))


def machine_md(d, lean):
    m, run, batch = d["machine"], d["run"], d["batch"]
    hits_b, hits_r = batch.get("hits", {}), run.get("hits", {})
    L = ["# Coverage pass: `%s`" % m, ""]
    L.append("Written by `tools/ruledraft/coverreport.py` from the run of `tools/ruledraft/cover.py` on 23 December 2026 "
             "(item 17 of the 23 December brainstorm). The rules are the theorems of [`lean/VisitRules.lean`](lean/VisitRules.lean); "
             "which rule applies to which visit of the run is computed, not proved.")
    L.append("")
    L.append("**The batch's window** (the last %s visits of %s steps): its %d rules covered %s of %s pairs of "
             "consecutive visits to the same end; %s were left. Now %s are covered by one rule each%s." % (
                 num(batch["pairs"] + 2), pw(d.get("steps", 1e9)), batch["batch_rules"], num(batch["batch_covered"]), num(batch["pairs"]),
                 num(batch["pairs"] - batch["batch_covered"]), num(batch["covered"]),
                 "" if batch["covered"] + batch["chains"] == batch["pairs"] and not batch["chains"] else
                 ", %s by a chain of rules, and %s are not covered" % (num(batch["chains"]), num(batch["uncovered"]))))
    L.append("")
    L.append("**The whole run** (every visit from blank tape to %s steps): %s pairs. %s are instances of one "
             "`visit_` rule. %s more are chains: the leg to the other end, %s visits there that are each an instance "
             "of a rule, and the leg back. %s." % (
                 pw(d.get("steps", 1e9)), num(run["pairs"]), num(run["covered"]), num(run["chains"]),
                 num(run["chain_links"] - 2 * run["chains"]),
                 "**None is left uncovered**" if not run["uncovered"] else "**%s are not covered** (listed below)" % num(run["uncovered"])))
    L.append("")
    lo = d.get("left_out")
    if lo:
        L.append("**Left out for size.** The search found %d more rules, nearly all used for a single visit and "
                 "together %.1f MB of proof. They are not in the Lean file (which is held under %.1f MB to keep the "
                 "repository and Lean's memory use small) and were not compiled, so the %s "
                 "and %s chains that depend on them are counted above as not covered." % (
                     lo["rules"], lo["characters"] / 1e6, lo["limit"] / 1e6, visits(run["left_out"]["pairs"]),
                     num(run["left_out"]["chains"])))
        L.append("")
    nk = {}
    for p in d["proved"]:
        nk[p["how"]] = nk.get(p["how"], 0) + 1
    L.append("**Rules:** %d (%s). %s" % (
        len(d["proved"]), ", ".join("%d %s" % (nk[k], k) for k in ("batch", "window", "open", "iterated", "observed tape", "leg") if k in nk),
        "Lean compiles the file." if lean and lean.get("ok") else
        ("**Lean does not compile the file.**" if lean else "")))
    L.append("")
    L.append("- *batch*: found by the batch decode pass (at least three visits, exponents change by constants).")
    L.append("- *window*: the same kind of rule for a visit seen once or twice.")
    L.append("- *open*: the end is what the symbolic run reaches, so new exponents are sums and multiples of old ones (a phase change).")
    L.append("- *iterated*: an open rule whose run goes through an inner loop: one round is proved for all block sizes, `k` rounds by induction on `k`, and the rule uses as many rounds as the shrinking block allows.")
    L.append("- *observed tape*: no variable at all: the run from this one tape, checked by Lean's kernel. It covers its visit and generalises nothing.")
    L.append("- *leg*: from a visit to one end to the next visit to the other end; used in chains.")
    L.append("")
    L.append("## The rules")
    L.append("")
    L.append("| rule | kind | visits in the batch window | visits in the whole run | from | to |")
    L.append("|---|---|---|---|---|---|")
    for p in d["proved"]:
        L.append("| `%s` | %s | %s | %s | `%s` | `%s` |" % (
            p["name"], HOW[p["how"]], num(hits_b.get(p["name"], 0)), num(hits_r.get(p["name"], 0)),
            clip(p["start"]), clip(p["end"])))
    L.append("")
    if run["uncovered"]:
        L.append("## Visits not covered")
        L.append("")
        if lo:
            L.append("- %s and %s chains whose rule was left out for size (above)." % (
                visits(run["left_out"]["pairs"]).capitalize(), num(run["left_out"]["chains"])))
        kinds = {}
        for u in run["open"]:
            k = kind_of_open(u).split(":")[0].split(" of ")[0].split(" whose")[0]
            kinds[k] = kinds.get(k, 0) + 1
        if len(run["open"]) > SHOWN:
            L.append("- By kind: %s. The first %d are listed; `cover.py --json` gives all of them." % (
                ", ".join("%s %s" % (num(n), k) for k, n in sorted(kinds.items(), key=lambda kv: -kv[1])), SHOWN))
        for u in run["open"][:SHOWN]:
            L.append("- %s end, steps %s to %s, `%s` to `%s`: %s." % (
                {"L": "Left", "R": "Right"}[u["side"]], num(u["step0"]), num(u["step1"]), clip(u["before"], 110),
                clip(u["after"], 110), kind_of_open(u)))
        L.append("")
    return "\n".join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir")
    ap.add_argument("--lean")
    a = ap.parse_args()
    lean = json.load(open(a.lean)) if a.lean else {}
    rows, data = [], {}
    for f in sorted(glob.glob(os.path.join(a.dir, "*.json"))):
        d = cover.trim(json.load(open(f)))
        m, run, batch = d["machine"], d["run"], d["batch"]
        with open(os.path.join(REPO, "holdouts", m, "COVERAGE.md"), "w") as g:
            g.write(machine_md(d, lean.get(m)))
        nk = {}
        for p in d["proved"]:
            nk[p["how"]] = nk.get(p["how"], 0) + 1
        kinds = {}
        for u in run.get("open", []):
            k = kind_of_open(u).split(":")[0].split(" of ")[0].split(" whose")[0]
            kinds[k] = kinds.get(k, 0) + 1
        data[m] = {"batch_pairs": batch["pairs"], "batch_rules": batch["batch_rules"], "batch_covered_before": batch["batch_covered"],
                   "batch_covered": batch["covered"], "batch_chains": batch["chains"], "batch_uncovered": batch["uncovered"],
                   "run_pairs": run["pairs"], "run_covered": run["covered"], "run_chains": run["chains"],
                   "run_chain_links": run["chain_links"], "run_uncovered": run["uncovered"], "rules": len(d["proved"]),
                   "rules_by_kind": nk, "steps": d.get("steps", 1e9), "max_file": d.get("max_file"), "open_kinds": kinds, "left_out": d.get("left_out"),
                   "run_left_out": run.get("left_out"), "lean": lean.get(m), "seconds": d["seconds"]}
        rows.append((m, data[m]))
    L = ["# Coverage pass over the ten machines whose visit rules covered 90% or more (23 December 2026)", ""]
    L.append("Item 17 of the 23 December brainstorm. The batch decode pass ([`DECODE_PASS.md`](DECODE_PASS.md)) proved visit "
             "rules in Lean for 36 machines; on ten of them the rules covered at least 90% of the pairs of consecutive "
             "visits to the same end among the last 20,000 visits of 10^9 steps. This pass goes through what was left, "
             "visit by visit, with [`tools/ruledraft/cover.py`](../tools/ruledraft/cover.py), and then through every "
             "visit of the run from blank tape. Each machine folder has a `COVERAGE.md` with its rules and what stays open.")
    L.append("")
    full = [m for m, x in rows if not x["run_uncovered"]]
    tot = {}
    for _, x in rows:
        for k, n in x["open_kinds"].items():
            tot[k] = tot.get(k, 0) + n
        if x["run_left_out"]:
            tot["left out"] = tot.get("left out", 0) + x["run_left_out"]["pairs"] + x["run_left_out"]["chains"]
    L.append("**Result.** On %d of the %d machines every visit of the first 10^9 steps is now an instance of a rule "
             "that Lean proves for all exponent values, or a chain of such rules. On the other %d, %s visits out of "
             "%s stay uncovered: %s where no single rule was found (most hold an inner loop: a block worked off by a "
             "number of round trips that grows with the block, with no visit to an end in between, which needs an "
             "iterated rule and not one more visit rule), %s far-end visits whose chain passes through one of those or "
             "has a leg that is not proved, %s not tried within the time budget of the search, and %s whose rule was "
             "found but left out of the Lean file for size." % (
                 len(full), len(rows), len(rows) - len(full), num(sum(x["run_uncovered"] for _, x in rows)),
                 num(sum(x["run_pairs"] for _, x in rows if x["run_uncovered"])),
                 num(sum(n for k, n in tot.items() if k not in ("chain", "not tried (time budget)", "left out"))),
                 num(tot.get("chain", 0)), num(tot.get("not tried (time budget)", 0)), num(tot.get("left out", 0))))
    L.append("")
    it = [(m, x["rules_by_kind"].get("iterated", 0), x["left_out"]) for m, x in rows if x.get("max_file")]
    if it:
        L.append("**Second step, iterated rules** ([`tools/ruledraft/itersym.py`](../tools/ruledraft/itersym.py)). "
                 "Where the symbolic run comes back to the same shape with exponents shifted by constants, one round "
                 "is proved for all exponents and `k` rounds by induction on `k`; visit rules and legs that pass "
                 "through such a loop are then theorems like the others. These proofs are long (100,000 to 280,000 "
                 "characters each), so the step is used on the %d machines where it lowers the uncovered count with "
                 "a rule file of at most %.0f MB (%s); the other machines keep the files of the first step, held "
                 "under 1 MB. On a partly covered machine that is not listed the loops are found as well, but at "
                 "this file size their proofs push out more one-off rules than they bring in." % (
                     len(it), max(x["max_file"] for _, x in rows if x.get("max_file")) / 1e6,
                     ", ".join("`%s`" % m for m, _, _ in it)))
        L.append("")
    longer = [(m, x["steps"]) for m, x in rows if x.get("steps", 1e9) != 1e9]
    if longer:
        L.append("**Longer runs.** %s: the pass was run again on a longer run, and the row below is for that run." % (
            "; ".join("`%s` to %s steps" % (m, pw(st)) for m, st in longer)))
        L.append("")
    L.append("**What this does and does not say.** A rule is a theorem: from every tape of its start shape the machine "
             "reaches the tape of its end shape. That the visits of the run are instances of the rules is computed "
             "(pattern and step count), not proved, and it is a statement about the first 10^9 steps only: a later "
             "phase can bring a visit of a new kind. So full coverage is a complete rule table for the run so far, "
             "not a proof that the machine never halts. No rule here reaches a halt.")
    L.append("")
    L.append("| machine | batch window: left uncovered before | now | whole run: pairs | one rule | chain of rules | not covered | rules (legs) | Lean |")
    L.append("|---|---|---|---|---|---|---|---|---|")
    for m, x in rows:
        ln = x["lean"]
        L.append("| [`%s`](%s/COVERAGE.md) | %s of %s | %s | %s | %s | %s | %s | %d (%d) | %s |" % (
            m, m, num(x["batch_pairs"] - x["batch_covered_before"]), num(x["batch_pairs"]),
            num(x["batch_uncovered"]), num(x["run_pairs"]), num(x["run_covered"]), num(x["run_chains"]),
            num(x["run_uncovered"]), x["rules"], x["rules_by_kind"].get("leg", 0),
            "compiles" if ln and ln.get("ok") else ("fails" if ln else "not run")))
    L.append("")
    L.append("## What the uncovered visits of the batch window were")
    L.append("")
    L.append("- **Phase changes.** A block is used up and the tape is rebuilt: `(011)^n` becomes `1^(3n+2)`, a block of "
             "ones becomes words of three cells, and so on. The batch reader only allowed new exponents of the form old "
             "plus a constant, and asked for three occurrences; a phase change happens once per phase. These are the "
             "*open* rules: the end of the rule is computed by the symbolic run.")
    L.append("- **Rare variants of a common rule**, at a block boundary or with a short block: *window* rules.")
    L.append("- **Far-end visits that span a whole phase.** Between two visits to one end the head makes thousands of "
             "visits to the other end. No single visit rule can cover that (the number of visits grows with the "
             "tape), but it is a chain: the leg out, the other end's rules, the leg back. The legs are proved as "
             "rules; the chain's length is the observed one, not a formula.")
    L.append("- **Regime changes with an inner loop**: still uncovered, see each machine's list.")
    L.append("")
    L.append("## Next")
    L.append("")
    L.append("- Turn each chain into one theorem: the other end's cycle iterated k times by induction (the form "
             "`rleaccel_lean.py` already writes for its `_iter` rules). With that the phase maps of the fully covered "
             "machines become Lean theorems instead of measured maps.")
    L.append("- The same iteration covers the inner loops of the regime changes.")
    L.append("- A closed rule table needs the set of tapes at phase starts to be described; the rules here are the "
             "transitions, the set is still open.")
    L.append("")
    with open(os.path.join(REPO, "holdouts", "COVERAGE_PASS.md"), "w") as f:
        f.write("\n".join(L))
    with open(os.path.join(REPO, "holdouts", "coverage_pass.json"), "w") as f:
        json.dump({"date": "2026-12-23", "steps": 1e9, "machines": data}, f, indent=1)
    print("wrote", len(rows), "machine reports")


if __name__ == "__main__":
    main()
