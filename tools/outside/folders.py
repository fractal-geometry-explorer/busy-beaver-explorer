"""Write holdouts/<machine>/OUTSIDE.md: what other people know about each of the 608 machines, in the machine's folder.

usage: python3 tools/outside/folders.py SRC [MACHINE...]

SRC holds google-deepmind/cryptids checkouts named in dm_extract.SOURCES (needed for the rule statements). Everything
else comes from this repository: holdouts/external.json, dm_frontier.json, known.json, dm_stepmaps_deep.json,
accel_runs.json, tools/outside/{sources,maps,runs}.json and tools/outside/halt_shapes. The six studied machines get the
file in their bb6-* folder.
Nothing is checked here except where the text says so.
"""
import math
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
HOLD = os.path.join(REPO, "holdouts")
sys.path[:0] = [HERE, HOLD]
import build_pages  # noqa: E402
import gen  # noqa: E402
from halt_shapes import page as halt_page  # noqa: E402

DATE = "25 December 2026"
WIKI = "https://wiki.bbchallenge.org/wiki/"
DM = "https://github.com/google-deepmind/cryptids/blob/"
CLASS = {"FixedArity": "a map on a fixed list of numbers", "Stack": "a pair of stacks of numbers",
         "Segmented": "a list of tape segments", "OneSidedWordStack": "two stacks of (word, repeat count) pairs",
         "WordRun": "runs of repeated words", "Odometer": "an odometer (carry through a list of digits)",
         "Transducer": "a finite transducer on two lists of tokens"}
MAX_RULES, MAX_CHARS = 60, 14000
GENERIC = re.compile(r"^(ms|mstep|multiStep|steps?|stepPlus|reaches\w*|Reaches\w*)_(zero|trans|congr|step_left|cons|refl|add|one|succ|stepStar\w*|single)\b")


def load(*p):
    with open(os.path.join(*p)) as f:
        return json.load(f)


def short(s):
    """Lean statement -> shorter text: bit lists as words, fewer casts"""
    s = re.sub(r"\(\((\[[01, ]*\]) : List \(Fin 2\)\) \^ ", r"(\1 ^ ", s)
    s = re.sub(r"\((\[[01, ]*\]) : List \(Fin 2\)\)", r"\1", s)
    s = re.sub(r"\((\d) : Fin [26]\)", r"\1", s)
    s = re.sub(r"\[([01](?:, [01])*)\]", lambda m: "[" + m.group(1).replace(", ", "") + "]", s)
    s = s.replace("(default : ListBlank (Fin 2))", "blank").replace("(default : zB)", "blank")
    s = s.replace("ListBlank (Fin 2)", "tape").replace("ListBlank.append ", "append ")
    return s


def rules_text(files):
    import dm_extract as X
    out, size, left = [], 0, 0
    st = X.statements(files)
    st.sort(key=lambda s: ("init" not in s[0], bool(re.search(r"aux|cons|_lemma|audit|closed", s[0]))))
    for name, binders, text, _ in st:
        text = re.split(r" ∧ GSFinalStepDir| \| (?:0|\[\]|_|\w+), ", text)[0]
        if GENERIC.search(name) or "Collatz" in text or ("Cfg (Fin 2) (Fin 6)" in binders and "evalOne" not in binders and "tape" not in
                                    short(binders) and "ℕ" in binders and "c₁" in binders):
            continue
        t = short((binders + " : " if binders else "") + text)
        if len(t) > 700 or len(out) >= MAX_RULES or size + len(t) > MAX_CHARS:
            left += 1
            continue
        out.append(f"{name}\n    {t}")
        size += len(t)
    return out, left


def description(files):
    """the longest module docstring of the files, without its title line"""
    best = ""
    for p in files:
        with open(p) as f:
            for d in re.findall(r"/-!(.*?)-/", f.read(), re.S):
                d = re.sub(r"^\s*#[^\n]*\n", "", d).strip()
                if "Do not modify" in d:
                    continue
                best = max(best, d, key=len)
    return best[:9000]


def pretty(x):
    if x > 1e15:                      # a tower-sized bound, x an exact integer
        e = math.floor(math.log10(x) + 1e-9)
        a = round(10 ** (math.log10(x) - e), 2) if e < 10 ** 6 else 1
        return f"10^({a:g}·10^{e:,})" if a != 1 else f"10^(10^{e:,})"
    return f"10^{x:,.0f}" if x >= 1000 else f"10^{x:.1f}"


def depth(x):
    """The exponent of an entry of our_depths.json."""
    return float(x["found"][3:].replace(",", ""))


def page(m, D, src):
    ext = D["ext"]["machines"].get(m, {})
    S = D["sources"]
    out = [f"# What others know about {m}", "",
           "Collected by `tools/outside/folders.py` on " + DATE + ". These are other people's results, quoted; they are "
           "checked here only where the text says so. Our own results are in `README.md` and `status.json`.", ""]
    facts = []
    # decision from outside
    for x in ([ext["merged"]] if "merged" in ext else []):
        facts.append(f"**Decided in busycoq** (Rocq, merged into its BB6 branch, pull request {x.get('pr')}): "
                     f"{x['claim']}. Files: " + ", ".join(f"`{f}`" for f in x.get("files", [])) + ".")
    if "external_proof" in ext:
        x = ext["external_proof"]
        facts.append(f"**Outside proof or run:** {x['claim']}, by {x['by']}: {x.get('url', '')}")
    if "wiki_solved" in ext:
        x = ext["wiki_solved"]
        facts.append(f"**Decided:** {x['claim']}, by {x['by']} ({x['date']}).")
    if "merged" not in ext:
        for x in ext.get("prs", []):
            facts.append(f"busycoq pull request {x['n']}: {x.get('claim', '')} (`{x.get('file', '')}`).")
    for x in ext.get("reductions", []):
        facts.append(f"busycoq pull request {x['n']} proves a reduction: {x['what']} (`{x['file']}`).")
    if facts:
        out += ["## Decisions and proofs", ""] + ["- " + f for f in facts] + [""]
    # deepmind
    files = D["files"].get(m, [])
    if files:
        out += ["## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)", ""]
        acc = [f for f in files if "Accelerations" in f["path"]]
        for f in files:
            kind = re.search(r"Accelerations/(\w+?)Reduction/", f["path"])
            what = ("reduction to " + CLASS[kind.group(1)]) if kind else "proof that it " + (
                "never halts" if "/NonHalt/" in f["path"] else "halts")
            if f["path"].endswith("/Proof.lean") and any(g["path"] == f["path"][:-11] + ".lean" for g in files):
                continue                    # the same reduction: its statement is in the file already listed
            name = "/".join(f["path"].split("/")[-2:]) if f["path"].endswith("/Proof.lean") else f["path"].split("/")[-1]
            out.append(f"- [{name}]({DM}{f['commit']}/{f['path']}) ({f['ref']} at `{f['commit']}`): {what}.")
        fr = D["frontier"].get(m, {})
        if fr:
            out.append(f"- Their family name: {fr['family']}." + (
                f" Their stated simulation reach: {pretty(fr['log10_reach'])} steps (7 December snapshot, method not stated)."
                if fr.get("log10_reach") else ""))
            h = fr.get("hardness")
            if h:
                out.append("- Their hardness note: " + "; ".join(f"{k}: {v}" for k, v in h.items()) + ".")
        dm = D["maps"].get(m)
        if dm:
            what = {"highLevelNext": "their contracted map `highLevelNext`", "next": "their map `next`",
                    "stepMacro": "their step function `stepMacro`", "stepStack": "their step function `stepStack`"
                    }.get(dm["fn"], "their proved rules, read as a rewriting system (rules we could not turn into code "
                                    "are left out)")
            out.append(f"- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), {what}. The first "
                       f"{dm['matched']} tapes it gives were found, in order, in this machine's own run from blank tape.")
        elif m in D["counters"]:
            f = D["counters"][m]["map"]
            out.append(f"- **Program:** [`tools/outside/counters/{f}`](../../tools/outside/counters/{f}), written by hand from "
                       "the rules inside their proof. Every rule was compared with direct runs from random states "
                       "(`tools/outside/counters/run.py check`).")
        elif acc and m in D["open"]:
            out.append("- No runnable copy: the file proves its rules but has no step function we could extract. "
                       "The rules are quoted below.")
        out.append("")
        doc = description([os.path.join(src, f["dir"], f["path"]) for f in files])
        if doc:
            out += ["### Their description", ""] + ["> " + ln if ln else ">" for ln in doc.strip().split("\n")] + [""]
        if acc and m in D["open"]:
            rules, left = rules_text([os.path.join(src, f["dir"], f["path"]) for f in acc])
            if rules:
                out += ["### Their proved rules", "",
                        "Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means \"reaches in one or more "
                        "steps\", `⊢*` \"in any number of steps\"); the names are the theorems in the file above."
                        + (f" {left} longer or further statements are only in the file." if left else ""), "", "```text"]
                out += rules + ["```", ""]
        out += halt_page.section(m)
    # busycoq
    bc = {f: h for f, h in S["busycoq"].get(m, {}).items()}
    if bc:
        out += [f"## busycoq (github.com/ccz181078/busycoq, BB6 at `{S['commits']['busycoq']}`)", ""]
        for f, hits in sorted(bc.items()):
            url = f"https://github.com/ccz181078/busycoq/blob/{S['commits']['busycoq']}/{f}"
            if not hits:
                out.append(f"- [{f}]({url}): the same table started in another state.")
            for h in hits:
                t = f"- [{f}, line {h['line']}]({url}#L{h['line']})"
                if h["partners"] and "<->" in h["stmt"]:
                    t += ": proved to halt together with " + ", ".join(f"`{p}`" for p in h["partners"][:3])
                elif h["stmt"]:
                    t += f": `{h['stmt']}`"
                out.append(t)
        out.append("")
    # others
    gh = S["github"].get(m, [])
    if gh:
        out += ["## Other repositories", ""]
        for repo, path, n in gh:
            c = S["commits"].get(repo, "HEAD")
            out.append(f"- [{repo}: {path or 'top folder'}](https://github.com/{repo}/tree/{c}/{path})"
                       + (f" ({n} files name this machine)" if n > 1 else ""))
        out.append("")
    # wiki, tracker
    w, k, t = S["wiki"].get(m, []), D["known"].get(m), ext.get("tracker", {})
    tr = S["tracker"].get(m, {})
    if w or k or t or tr:
        out += ["## Wiki and community tracker", ""]
        if k:
            out.append("- Wiki: " + (f"**{k[0]}**, " if k[0] else "") + k[1] + ".")
        if w:
            out.append("- Wiki pages that name it (export of 17 November 2026): "
                       + ", ".join(f"[{x}]({WIKI}{x.replace(' ', '_')})" for x in w[:8]) + ".")
        if t.get("class"):
            out.append(f"- Tracker class: {t['class']}" + (", listed as a cryptid" if t.get("cryptid") else "") + ".")
        for key, lab in (("notes", "Tracker note"), ("new_note", "Newer tracker"), ("simulated", "Tracker: simulated to")):
            if tr.get(key):
                out.append(f"- {lab}: {tr[key]}")
        out.append("")
    # use
    if m in D["open"]:
        out += ["## Used here", ""] + ["- " + u for u in use(m, D)] + [""]
    if len(out) <= 4:
        out += ["Nothing found.", ""]
    return "\n".join(out)


# A studied machine without a status.json has no cards to read a depth from.  bb6-holdout follows the run to width 2^43
# (bb6-holdout/blankrun/README.md), and its steps grow like 0.0224 width^3 (bb6-holdout/README.md, "The depth in steps").
NO_CLAIMS_REACH = {"1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE": (37.2, "estimated from a tape width of 2^43")}


def use(m, D):
    u = []
    ours = D["reach"].get(m)
    r = D["runs"].get(m)
    if m in D["deep"]["machines"]:
        x = D["deep"]["machines"][m]
        u.append(f"DeepMind's step map ran here for {x['macro_steps']:,} macro steps ({x['budget_s']} seconds, 7 December), no halt "
                 "(`holdouts/dm_stepmaps_deep.json`).")
    if m in D["wordrun"]:
        u.append(f"DeepMind's word-run map ran here for {D['wordrun'][m]:,} macro steps (5 December), no halt.")
    if m in D["counters"]:
        c = D["counters"][m]
        u.append(f"DeepMind's map ran here for {c['macro']:,} macro steps ({c['seconds']} seconds, {DATE}), no halt. That is "
                 f"more than {pretty(c['log10'])} machine steps (`tools/outside/counters/runs.json`).")
    if r:
        t = f"DeepMind's map ran here for {r['macro']:,} macro steps ({r['seconds']} seconds, {DATE}), no halt"
        if r["digits"] > 15:
            t += f". The largest number in its state then had {r['digits']:,} digits"
        u.append(t + " (`tools/outside/runs.json`).")
    if not (r or m in D["deep"]["machines"] or m in D["wordrun"] or m in D["counters"]):
        u.append("No simulation here has used an outside map." if m in D["maps"] else
                 "No runnable outside map, so no simulation here uses one.")
    if ours:
        u.append(f"Deepest run in our ledger: {pretty(ours[0])} steps ({ours[1]}).")
    x = D["depths"].get(m)
    best = ours[0] if ours else 0
    if x and depth(x) > best + 1:
        best = depth(x)
        u.append(f"Our own model ran deeper, a run that the ledger does not count: {x['found']} {x['unit']} without a halt (`{x['in']}`, "
                 "computed; `tools/outside/our_depths.json`).")
    fr = D["frontier"].get(m, {}).get("log10_reach")
    if fr and ours and fr > best + 1:
        u.append(f"DeepMind states a deeper reach ({pretty(fr)}).")
    if m in D["ownmap"]:
        x = D["ownmap"][m]
        u.append(f"We have our own proved map: `lean/{x['file']}` (state {x['state']}, halts when {x['halts_when']}).")
    return u


def data():
    D = {"ext": load(HOLD, "external.json"), "frontier": load(HOLD, "dm_frontier.json")["machines"],
         "known": load(HOLD, "known.json"), "deep": load(HOLD, "dm_stepmaps_deep.json"),
         "ownmap": load(HOLD, "reductions.json")["maps"], "sources": load(HERE, "sources.json"),
         "counters": load(HERE, "counters", "runs.json"),
         "depths": load(HERE, "our_depths.json")["machines"],
         "maps": load(HERE, "maps.json")["machines"], "runs": load(HERE, "runs.json")["machines"]}
    D["files"] = D["sources"]["deepmind"]
    D["wordrun"] = D["sources"]["wordrun_runs"]
    D["open"], D["reach"], D["dir"] = set(), {}, {}
    specs = [(n, os.path.join(HOLD, n), s) for n, s in build_pages.specs()]
    specs += [(s["machine"], os.path.join(REPO, gen.STUDIED[s["machine"]]), s) for _, _, s in build_pages.studied_specs()]
    for m, d, spec in specs:
        D["dir"][m] = d
        if spec.get("decision", "open") in (None, "open"):
            D["open"].add(m)
        r = build_pages.deepest_run(spec)
        if r:
            D["reach"][m] = r
    for m, r in NO_CLAIMS_REACH.items():
        D["reach"].setdefault(m, r)
    for m, d in gen.STUDIED.items():        # studied machines without a claims file
        if m not in D["dir"]:
            D["dir"][m] = os.path.join(REPO, d)
            D["open"].add(m)
    return D


def main(argv):
    src, only = argv[0], set(argv[1:])
    D = data()
    n = 0
    for m in (r["machine"] for r in gen.load_triage()):
        if only and m not in only:
            continue
        d = D["dir"][m]
        with open(os.path.join(d, "OUTSIDE.md"), "w") as f:
            f.write(page(m, D, src).rstrip() + "\n")
        n += 1
    print(n, "folders,", len(D["open"]), "machines open")


if __name__ == "__main__":
    main(sys.argv[1:])
