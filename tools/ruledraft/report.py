#!/usr/bin/env python3
"""Per-machine DRAFT_RULES.md and the summary DECODE_PASS.md from the batch results of ruledraft.py and deepview.py.

    python3 report.py DIRECT_DIR DEEP_DIR MACHINES.txt [--repo REPO] [--date "21 December 2026"]

DIRECT_DIR and DEEP_DIR hold one MACHINE.json each (batch.py, batch.py --deep).  Writes
holdouts/<machine>/DRAFT_RULES.md for every machine of the list, holdouts/DECODE_PASS.md and
holdouts/decode_pass.json.
"""
import argparse
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ruledraft  # noqa: E402

VERDICT = {
    "drafted": "a short table covers the run",
    "mostly": "a short table covers most of the run, with rare exceptions",
    "scattered": "many kinds of change, none dominant",
    "open-ended": "new kinds of change keep appearing",
    "no-words": "the tape is not made of short repeated words",
    "too few events": "too few visits to the tape ends to compare",
    "halted": "halted",
    "error": "the program failed",
}


def load(d, m):
    p = os.path.join(d, m + ".json")
    if not os.path.exists(p):
        return None
    with open(p) as f:
        r = json.load(f)
    clean(r.get("rules"))
    for p in (r.get("phase_level") or {}).values():
        clean(p.get("rules"))
    return r


def pct(x):
    return "%.0f%%" % (100 * x)


def why(d, g):
    """A few sentences: what the run is at the level of words, and what stands in the way of a rule table."""
    out = []
    if d is None or "pairs" not in d:
        return "No direct-run table."
    v = d["verdict"]
    if v in ("drafted", "mostly"):
        out.append("At 10^9 steps the visits to the tape ends follow %d kinds of change, and the 10 most common cover "
                   "%s of them, so the run inside a phase is a short rule table (below)." % (d["kinds"], pct(d["cover_top10"])))
    elif v == "no-words":
        out.append("%s of the tape is not covered by repeated words of up to 12 cells, so the word view itself "
                   "does not fit: the structure, if any, is in longer or irregular words." % pct(d["literal_frac"]))
    else:
        out.append("At 10^9 steps the %d visits to the tape ends show %d different kinds of change (%d of them first "
                   "seen in the second half); the 10 most common cover only %s." % (
                       d["pairs"], d["kinds"], d["kinds_late_new"], pct(d["cover_top10"])))
    if "deep_frac" in d:
        if d["deep_frac"] > 0.25:
            out.append("A visit often changes the tape far from the end the head came from (%s of visits change a "
                       "word in the far half; median %d words changed, 90th percentile %d): the interior is "
                       "rewritten all the time, as in a gas of moving defects, not only at the ends." % (
                           pct(d["deep_frac"]), d["changes_median"], d["changes_p90"]))
        elif d["still_frac"] > 0.3:
            out.append("%s of visits change no word at all (only exponents near the end move)." % pct(d["still_frac"]))
        else:
            out.append("Changes stay near the ends (only %s of visits reach the far half; median %d words changed)." % (
                pct(d["deep_frac"]), d["changes_median"]))
    if d.get("tokens_first_last") and d["tokens_first_last"][1] > 2 * max(1, d["tokens_first_last"][0]) + 10:
        out.append("The number of words on the tape keeps growing (%d → %d over the window), so a rule table needs "
                   "list-level rules, not a fixed set of registers." % tuple(d["tokens_first_last"]))
    if g and "pairs" in g:
        dg = g["deep"]
        s = "The accelerated run (rleaccel_rec, setting %s) reached about 10^%s steps" % (dg["setting"], dg["log10steps"])
        ph = g.get("phase_level") or {}
        tot = sum(p["stats"]["pairs"] for p in ph.values())
        if tot:
            k = sum(p["stats"]["kinds"] for p in ph.values())
            un = sum(p["stats"]["unexplained_laws_top"] for p in ph.values())
            s += "; between its phase starts there are %d kinds of change in %d phases" % (k, tot)
            if k <= max(3, tot // 4):
                s += ", a candidate phase map"
            if un:
                s += ", and %d exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8)" % un
        s += "."
        out.append(s)
    elif g and g.get("deep"):
        out.append("The accelerated run (setting %s, about 10^%s steps) gave too few end visits to compare." % (
            g["deep"].get("setting"), g["deep"].get("log10steps")))
    return " ".join(out)


FRAC = re.compile(r"(-?\d+)/(\d+)")


def clean_law(s):
    """Drop laws from runs made before ruledraft.small(): coefficients with big fractions, residue splits."""
    for a, b in FRAC.findall(s):
        if abs(int(a)) > 64 or int(b) > 16:
            return s.split("→")[0] + "→ ? (no small affine law)"
    if " mod " in s and s.count("≡") >= 2 and "·" not in s:
        return s.split("→")[0] + "→ ? (no small affine law)"
    return s


def clean(rules):
    for ru in rules or []:
        ru["laws"] = [clean_law(l) for l in ru["laws"][:12]] + (["…"] if len(ru["laws"]) > 12 else [])
    return rules


def rules_md(rules, lim=10):
    L = ["| # | count | side, states | exponents moved | rewrite | laws | steps |", "|---|---|---|---|---|---|---|"]
    for i, ru in enumerate(rules[:lim], 1):
        rw = "" if not ru["rewrite"] else "at %s: `%s` → `%s`" % (ru["rewrite"]["at"], ru["rewrite"]["from"] or "∅",
                                                                  ru["rewrite"]["to"] or "∅")
        L.append("| %d | %d | %s %s | %s | %s | %s | %s |" % (
            i, ru["count"], ru["side"], ru["states"], ", ".join(ru["moved"]) or "none", rw,
            "; ".join(ru["laws"]).replace("|", "/"), ", ".join(s if isinstance(s, str) else ruledraft.big(s) for s in ru["steps"])))
    return L


def machine_md(m, fam, known, d, g, date):
    L = ["# Draft rule table: `%s`" % m, ""]
    L.append("Batch decode pass of %s (item 20 of the 21 December brainstorm), family %s. Everything on this page is "
             "read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to "
             "prove (for example with `bbtools.symtm`) before it is used." % (date, fam))
    L.append("")
    if known:
        L.append("**Already recorded:** " + known)
        L.append("")
    L.append("**Why a rule table is or is not there yet.** " + why(d, g))
    L.append("")
    if d and "pairs" in d:
        L.append("## Direct run: visits to the tape ends")
        L.append("")
        L.append("%s steps from blank tape; the last %d of %d visits (from step %d). **Verdict: %s** (%s). "
                 "Kinds: %d in %d consecutive same-side pairs; top 5 cover %s, top 10 %s, kinds seen 3 or more times "
                 "%s. Cells not in repeated words: %s." % (
                     "{:.0e}".format(d["steps"]).replace("e+0", "e"), d["events_used"], d["events_total"],
                     d.get("first_event_step", 0), d["verdict"], VERDICT.get(d["verdict"], ""), d["kinds"], d["pairs"],
                     pct(d["cover_top5"]), pct(d["cover_top10"]), pct(d["cover_rec3"]), "%.1f%%" % (100 * d["literal_frac"])))
        L.append("")
        L.append("Words: " + ", ".join("`%s = %s`" % (k, v) for k, v in d["vocab"].items()))
        L.append("")
        L.append("Last tape (from the left): `%s`" % d["tape_last"])
        L.append("")
        L += rules_md(d["rules"])
        L.append("")
        for side, p in (d.get("phase_level") or {}).items():
            st = p["stats"]
            L.append("**Phase level, side %s.** %d phase starts (a change of a kind not seen in the last four), "
                     "%d kinds of change between consecutive starts, top 10 cover %s." % (
                         side, st["phases"], st["kinds"], pct(st["cover_top10"])))
            L.append("")
            L += rules_md(p["rules"], 6)
            L.append("")
    elif d:
        L.append("Direct run: %s." % (d.get("verdict") or "no result"))
        L.append("")
    if g and "pairs" in g:
        dg = g["deep"]
        L.append("## Accelerated run: macro tapes at the ends")
        L.append("")
        L.append("`rleaccel_rec` with setting `%s` (block size and back symbol chosen by its probe), %d macro steps, "
                 "about 10^%s machine steps, ended by %s. Each token is a run of one %d-cell block. %d end visits "
                 "(10^%s to 10^%s steps); %d kinds of change, top 10 cover %s." % (
                     dg["setting"], dg["macro"], dg["log10steps"], dg["end"], len(next(iter(g["vocab"].values()))),
                     g["events_used"], g.get("first_event_log10step"), g.get("last_event_log10step"), g["kinds"],
                     pct(g["cover_top10"])))
        L.append("")
        L.append("Blocks: " + ", ".join("`%s = %s`" % (k, v) for k, v in g["vocab"].items()))
        L.append("")
        L.append("Last tape: `%s`" % g["tape_last"][:600])
        L.append("")
        L += rules_md(g["rules"], 8)
        L.append("")
        for side, p in (g.get("phase_level") or {}).items():
            st = p["stats"]
            L.append("**Phase level, side %s.** %d phase starts, %d kinds of change between them." % (
                side, st["phases"], st["kinds"]))
            L.append("")
            L += rules_md(p["rules"], 6)
            L.append("")
    elif g:
        L.append("Accelerated run: %s (setting %s, 10^%s steps)." % (g.get("verdict"), (g.get("deep") or {}).get("setting"),
                                                                    (g.get("deep") or {}).get("log10steps")))
        L.append("")
    L.append("Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. "
             "`x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new "
             "ones. Regenerate: `python3 tools/ruledraft/ruledraft.py %s` and `python3 tools/ruledraft/deepview.py %s`."
             % (m, m))
    return "\n".join(L) + "\n"


def esc(s):
    return str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def rules_html(rules, lim=8):
    rows = ["<div style=\"overflow-x:auto\"><table class=\"tbl\"><thead><tr><th>visits</th><th>end, states</th>"
            "<th>exponents moved</th><th>words rewritten</th><th>laws</th></tr></thead><tbody>"]
    for ru in rules[:lim]:
        rw = "" if not ru["rewrite"] else "at %s: <code>%s</code> &rarr; <code>%s</code>" % (
            esc(ru["rewrite"]["at"]), esc(ru["rewrite"]["from"] or "∅"), esc(ru["rewrite"]["to"] or "∅"))
        rows.append("<tr><td>%d</td><td>%s %s</td><td>%s</td><td>%s</td><td>%s</td></tr>" % (
            ru["count"], ru["side"], esc(ru["states"]), esc(", ".join(ru["moved"]) or "none"), rw,
            esc("; ".join(ru["laws"]))))
    rows.append("</tbody></table></div>")
    return "".join(rows)


def section(m, d, g, pv, date):
    html = ["<p>Batch decode pass of %s: the tape at each visit of the head to an end cell, read as words, and the "
            "change from one visit to the next at the same end, grouped into kinds. Observed on bounded runs, not "
            "proved (except the visit rules marked as Lean theorems). Full table: <code>holdouts/%s/DRAFT_RULES.md</code>.</p>"
            % (date, m)]
    html.append("<p>" + re.sub(r"10\^(\d+)", r"10<sup>\1</sup>", esc(why(d, g))) + "</p>")
    if d and "rules" in d:
        html.append("<p>Words: %s. Commonest kinds of change at 10<sup>9</sup> steps (<code>N</code><i>j</i>: the "
                    "<i>j</i>-th word from the end the head is at, <code>F</code><i>j</i> from the other end, "
                    "<code>M</code> inside):</p>" % ", ".join("<code>%s = %s</code>" % (k, v) for k, v in d["vocab"].items()))
        html.append(rules_html(d["rules"], 6))
    if pv and pv.get("proved"):
        html.append("<p><b>Proved in Lean</b> (<code>lean/VisitRules.lean</code>, every value of the variables, any "
                    "tape beyond the window): %d visit rules, which apply to %d of the %d observed consecutive "
                    "visits.</p>" % (len(pv["proved"]), pv["covered"], pv["pairs"]))
    return {"id": "draft-rules", "eyebrow": "Batch decode pass", "heading": "Draft rule table", "html": html}


def claims_for(m, d, g, pv, date, lean_ok):
    out = []
    txt = why(d, g)
    if d and d.get("rules"):
        top = []
        for ru in d["rules"][:3]:
            s = "%s-end visits %s (%d times): %s" % (ru["side"], ru["states"], ru["count"], "; ".join(ru["laws"]) or
                                                      "no exponent moves")
            if ru["rewrite"]:
                s += ", rewriting %s to %s at %s" % (ru["rewrite"]["from"] or "nothing", ru["rewrite"]["to"] or "nothing",
                                                     ru["rewrite"]["at"])
            top.append(s)
        txt += " Commonest kinds: " + " | ".join(top) + "."
    out.append({"level": "heuristic", "title": "Draft rule table (batch decode pass, %s): %s" % (
        date, (d or {}).get("verdict", "no table")), "text": esc(txt),
        "where": "<code>holdouts/%s/DRAFT_RULES.md</code>, <code>tools/ruledraft/</code>" % m})
    if pv and pv.get("proved") and lean_ok:
        ex = pv["proved"][0]
        out.append({"level": "kernel", "title": "Visit-to-visit rules (%d, Lean)" % len(pv["proved"]),
                    "text": "Each rule takes the tape at one visit of the head to an end cell to the tape at the next "
                            "visit to that end, for every value of its variables and any tape beyond its window, "
                            "proved by a symbolic run (single steps and shift rules) written out for Lean's kernel. "
                            "Together they apply to %d of the %d consecutive visits observed in the last visits of "
                            "10<sup>9</sup> steps. Example: <code>%s</code> to <code>%s</code>." % (
                                pv["covered"], pv["pairs"], esc(ex["start"]), esc(ex["end"])),
                    "where": "<code>VisitRules.lean</code> (generated by <code>tools/ruledraft/autoprove.py</code>)"})
    return out


def apply_status(m, d, g, pv, date, lean_ok, repo):
    p = os.path.join(repo, "holdouts", m, "status.json")
    if not os.path.exists(p):
        return False
    with open(p) as f:
        s = json.load(f)
    claims = [c for c in s.get("claims", []) if not str(c.get("title", "")).startswith(("Draft rule table (batch decode pass",
                                                                                         "Visit-to-visit rules ("))]
    new = claims_for(m, d, g, pv, date, lean_ok)
    k = next((i for i, c in enumerate(claims) if c.get("level") == "open"), len(claims))
    s["claims"] = claims[:k] + new + claims[k:]
    ex = s.get("explainer")
    if isinstance(ex, dict):
        secs = [x for x in ex.get("sections", []) if x.get("id") != "draft-rules"]
        # before the "Related machines" section, which holdouts/related.py keeps last
        at = next((i for i, x in enumerate(secs) if x.get("id") == "related-machines"), len(secs))
        secs.insert(at, section(m, d, g, pv, date))
        ex["sections"] = secs
    with open(p, "w") as f:
        json.dump(s, f, indent=1, ensure_ascii=False)
        f.write("\n")
    return True


def add_to_check(repo, m):
    p = os.path.join(repo, "holdouts", m, "lean", "check.sh")
    if not os.path.exists(p):
        return False
    t = open(p).read()
    if "VisitRules.lean" in t:
        return True
    lines = t.rstrip("\n").split("\n")
    for i in range(len(lines) - 1, -1, -1):
        if "tools/lean/check.sh" in lines[i] and "Machine.lean" in lines[i]:
            lines[i] = lines[i].rstrip() + " VisitRules.lean"
            with open(p, "w") as f:
                f.write("\n".join(lines) + "\n")
            return True
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("direct")
    ap.add_argument("deep")
    ap.add_argument("machines")
    ap.add_argument("--prove", help="directory of provebatch.py results")
    ap.add_argument("--apply", action="store_true", help="also write status.json claims, explainer sections and Lean")
    ap.add_argument("--repo", default=os.path.join(HERE, "..", ".."))
    ap.add_argument("--date", default="21 December 2026")
    a = ap.parse_args()
    import autoprove
    rank = {x["m"]: x for x in json.load(open(os.path.join(a.repo, "holdouts", "ranking.json")))["machines"]}
    rows = []
    for line in open(a.machines):
        if not line.strip():
            continue
        m, fam = line.split()[:2]
        d, g = load(a.direct, m), load(a.deep, m)
        pv = load(a.prove, m) if a.prove else None
        lean_ok = False
        if a.apply and pv and pv.get("proved"):
            ok = autoprove.write_and_check(pv, True)
            lean_ok = bool(ok and ok[0])
            if lean_ok:
                add_to_check(a.repo, m)
            else:
                vr = os.path.join(a.repo, "holdouts", m, "lean", "VisitRules.lean")
                if os.path.exists(vr):
                    os.remove(vr)
                print("LEAN FAILED", m, (ok or ("", ""))[1][-500:])
        known = (rank.get(m) or {}).get("why", "")
        md = machine_md(m, fam, known, d, g, a.date)
        if pv and pv.get("proved"):
            md += "\n## Visit rules proved in Lean\n\n"
            if lean_ok or not a.apply:
                md += ("`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): %d rules, each for every value "
                       "of its variables and any tape beyond its window; together they apply to %d of the %d observed "
                       "consecutive visits.\n\n" % (len(pv["proved"]), pv["covered"], pv["pairs"]))
                for p in pv["proved"]:
                    md += "- `%s` (%d visits): `%s` → `%s`\n" % (p["name"], p["count"], p["start"], p["end"])
            else:
                md += "The generated rules did not compile; none are claimed.\n"
        if pv and pv.get("lean_dropped"):
            md += ("\nVisit rules found by the auto-prover but dropped because Lean timed out on them (2,000,000 "
                   "heartbeats): %s.\n" % ", ".join("`%s`" % n for n in pv["lean_dropped"]))
        folder = os.path.join(a.repo, "holdouts", m)
        if os.path.isdir(folder):
            with open(os.path.join(folder, "DRAFT_RULES.md"), "w") as f:
                f.write(md)
            if a.apply:
                apply_status(m, d, g, pv, a.date, lean_ok, a.repo)
        row = {"m": m, "fam": fam, "verdict": (d or {}).get("verdict"), "why": why(d, g)}
        for k in ("kinds", "pairs", "kinds_late_new", "cover_top10", "literal_frac", "deep_frac", "changes_median"):
            row[k] = (d or {}).get(k)
        if g and g.get("deep"):
            row["deep_setting"] = g["deep"]["setting"]
            row["deep_log10"] = g["deep"]["log10steps"]
            row["deep_verdict"] = g.get("verdict")
            ph = g.get("phase_level") or {}
            row["deep_phase_kinds"] = sum(p["stats"]["kinds"] for p in ph.values())
            row["deep_phase_pairs"] = sum(p["stats"]["pairs"] for p in ph.values())
        if pv:
            row["visit_rules"] = len(pv.get("proved", [])) if (lean_ok or not a.apply) else 0
            row["visit_cover"] = pv.get("cover") if (lean_ok or not a.apply) else 0
        rows.append(row)
    with open(os.path.join(a.repo, "holdouts", "decode_pass.json"), "w") as f:
        json.dump({"_about": "Batch decode pass over the machines ranked 'Not decoded yet' (tools/ruledraft, %s). "
                             "Heuristic: read off bounded runs; only visit_rules are proved (Lean)." % a.date,
                   "machines": rows}, f, indent=1)
    summary_md(rows, a.repo, a.date)
    print(len(rows), "machines")


def summary_md(rows, repo, date):
    import collections
    L = ["# Batch decode pass over the machines not decoded yet (%s)" % date, ""]
    L.append("Item 20 of the 21 December brainstorm: the %d holdouts ranked *Not decoded yet* in `RANKING.md`, each "
             "run through the draft-rule-table reader of [`tools/ruledraft`](../tools/ruledraft/README.md). For every "
             "machine the tape is read as repeated words at each visit of the head to an end of the tape, and the "
             "change from one visit to the next at the same end is sorted into kinds; a short list of kinds that "
             "covers the run is a draft rule table. The same is done on the accelerated run (`rleaccel_rec`), which "
             "reaches the phases of counters far beyond direct simulation, and the visit rules that can be proved "
             "for every exponent value are proved in Lean. Each machine folder has a `DRAFT_RULES.md`; the numbers "
             "are in `decode_pass.json`. Everything except the Lean visit rules is observed, not proved." % len(rows))
    L.append("")
    cnt = collections.Counter(r["verdict"] for r in rows)
    L.append("**Verdicts (direct run, 10^9 steps).** " + ", ".join("%s: %d" % (k, v) for k, v in cnt.most_common()) + ".")
    L.append("")
    nl = sum(1 for r in rows if r.get("visit_rules"))
    if nl:
        L.append("**Lean.** Visit rules proved for %d machines (%d rules); on %d of them they cover at least 90%% of "
                 "the observed visits." % (nl, sum(r.get("visit_rules") or 0 for r in rows),
                                            sum(1 for r in rows if (r.get("visit_cover") or 0) >= 0.9)))
        L.append("")
    fams = collections.defaultdict(list)
    for r in rows:
        fams[r["fam"]].append(r)
    L.append("| family | machines | drafted | mostly | scattered | open-ended | no words | with Lean visit rules |")
    L.append("|---|---|---|---|---|---|---|---|")
    for f, rs in fams.items():
        c = collections.Counter(r["verdict"] for r in rs)
        L.append("| %s | %d | %d | %d | %d | %d | %d | %d |" % (f, len(rs), c["drafted"], c["mostly"], c["scattered"],
                                                               c["open-ended"], c["no-words"],
                                                               sum(1 for r in rs if r.get("visit_rules"))))
    L.append("")
    L.append("## Every machine")
    L.append("")
    L.append("| machine | family | verdict | kinds / visits | top 10 cover | deep changes | accelerated run | Lean visit rules |")
    L.append("|---|---|---|---|---|---|---|---|")
    for r in rows:
        acc = ""
        if r.get("deep_setting"):
            acc = "%s, 10^%s, %s" % (r["deep_setting"], r["deep_log10"], r.get("deep_verdict"))
        lr = ""
        if r.get("visit_rules"):
            lr = "%d (%.0f%%)" % (r["visit_rules"], 100 * (r.get("visit_cover") or 0))
        name = "`%s`" % r["m"]
        if os.path.isdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "holdouts", r["m"])):
            name = "[%s](%s/DRAFT_RULES.md)" % (name, r["m"])
        L.append("| %s | %s | %s | %s / %s | %s | %s | %s | %s |" % (
            name, r["fam"], r["verdict"], r.get("kinds"), r.get("pairs"),
            "" if r.get("cover_top10") is None else pct(r["cover_top10"]),
            "" if r.get("deep_frac") is None else pct(r["deep_frac"]), acc, lr))
    L.append("")
    L.append("*Deep changes*: share of visits that change a word in the far half of the tape. A high share means the "
             "interior is rewritten all the time (a defect gas or a whole-tape sweep), so no rule table of end events "
             "can be short. *Accelerated run*: setting of `rleaccel_rec`, steps reached, verdict of the same reader on "
             "its macro tapes.")
    with open(os.path.join(repo, "holdouts", "DECODE_PASS.md"), "w") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
