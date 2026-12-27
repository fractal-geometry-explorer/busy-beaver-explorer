#!/usr/bin/env python3
"""One count of the holdouts, and the progress page (brainstorm items 29 and 30 of 21 December 2026).

usage: python3 holdouts/progress.py            write progress.json and every count marker
       python3 holdouts/progress.py --check    fail if progress.json or a marker is out of date (run by the tests)
       python3 holdouts/progress.py --page     write pages/holdouts/progress.html from progress.json (Pages workflow)

**The count.** A holdout is *undecided* when its standing on the holdout map (build_pages.standing) is open, cryptid
or pr: no proof that this repository checked or that was merged upstream and compiled here. regroup.py (FAMILIES.md)
uses the same rule. The numbers are computed here from every status.json and external.json, never typed by hand:
a Markdown or HTML file shows one as

    <!-- n:undecided -->466<!-- /n -->

and this script rewrites the number between the two comments. The names are the keys of "counts" in progress.json
(total, list, decided, undecided, undecided_on_list, decided_here, decided_outside, halts, nonhalting). `--check`
fails when any marker in the repository disagrees, so a pull request that decides a machine must run this script.

**The progress page.** For every decided machine, progress.json records the first proof we know of (its date, who
wrote it, and whether that was this repository, a busycoq contributor, DeepMind's cryptids or someone else), whether
the decision was accepted upstream (merged into busycoq's BB6 branch, or dropped from bbchallenge's 465 list), and
the proof technique. Outside proofs carry their own dates in external.json. A proof written here is dated by the first
commit that set its status.json "decision" (git log); those dates are kept in progress.json so the Pages workflow,
which has no history, can build the page.

The technique is one of the shapes of recent-proofs/technique-survey-nov26.md (H1 to H3 for halting, N1 to N5 for
non-halting), read from the survey's own table of pull requests and machines; otherwise from keywords in the pull
request title or the machine's summary; otherwise a generic class. Each row says which of the three it came from.
"""
import datetime
import html
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import build_pages as bp  # noqa: E402

OUT = os.path.join(HERE, "progress.json")
PAGE = os.path.join(REPO, "pages", "holdouts", "progress.html")
MARK = re.compile(r"(<!-- n:([a-z_]+) -->)([^<]*)(<!-- /n -->)")
SKIP_DIRS = {".git", "archive", "node_modules", ".lake", "build"}

GROUPS = {
    "here": "This repository",
    "busycoq": "busycoq contributors",
    "deepmind": "DeepMind (cryptids)",
    "other": "Other outside provers",
}

TECHNIQUES = {
    "H1": "Verified fast simulator run to the halt",
    "H2": "Closed-form jumps to the halt",
    "H3": "Segmented replay with a guesser",
    "H": "Halting: macro rules, then compute",
    "N1": "Eventual regularity (translated cycler or exact bouncer)",
    "N2": "Attractor on linear forms",
    "N3": "A weaker invariant than the orbit",
    "N4": "Recursive sweeps with a carry",
    "N5": "Closed finite set of classes or token simulators",
    "NA": "Automaton or tape-language invariant (n-gram, pushdown, DFA, transducer)",
    "NC": "Counter or Collatz-like rules (proof shape not classified)",
    "EQ": "Equivalent to, or the same run as, a decided machine",
    "N": "Non-halting, technique not classified",
}

# recent-proofs/technique-survey-nov26.md, part 1: busycoq pull requests and our own machines by shape.
SURVEY_PRS = {}
for code, prs in {"H1": [59, 82, 84, 93, 100, 106, 111], "H2": [81, 83, 88, 89, 91, 94, 105], "H3": [60],
                  "N1": [43, 61, 62, 63, 95, 107], "N2": [78, 79, 80, 86], "N3": [97, 113, 110, 90, 92, 103],
                  "N4": [112, 114, 115, 116, 117, 118, 119], "N5": [85, 87, 96, 104]}.items():
    for n in prs:
        SURVEY_PRS[n] = code
SURVEY_MACHINES = {
    "1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE": "H1", "1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB": "H1",
    "1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---": "H1", "1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE": "H1",
    "1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC": "H3",
    "1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---": "N1", "1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA": "N1",
    "1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---": "N3",
    "1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA": "N5", "1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC": "N5",
}
KEYWORDS = [  # (pattern, code), tried in order on the pull request titles, then on the summary
    (r"translated cycl|exact bouncer|becomes an? (exact )?bouncer|eventually periodic", "N1"),
    (r"equivalen|same orbit|same table as|same run as|joins the run", "EQ"),
    (r"n-gram|pushdown|\bdfa\b|transducer|closed tape language|regular language|\bctl\b", "NA"),
    (r"counter|collatz|odometer", "NC"),
]

MONTHS = {m: i for i, m in enumerate(["January", "February", "March", "April", "May", "June", "July", "August",
                                      "September", "October", "November", "December"], 1)}


def iso(d):
    """'2026-11-26' or '26 November 2026' as '2026-11-26'; '' if neither."""
    if not d:
        return ""
    d = str(d).strip()
    if re.fullmatch(r"\d{4}-\d{2}-\d{2}", d):
        return d
    m = re.fullmatch(r"(\d{1,2}) ([A-Z][a-z]+) (\d{4})", d)
    if m and m.group(2) in MONTHS:
        return f"{m.group(3)}-{MONTHS[m.group(2)]:02d}-{int(m.group(1)):02d}"
    return ""


def index_rows():
    with open(os.path.join(HERE, "triage.json")) as f:
        triage = json.load(f)
    with open(os.path.join(HERE, "known.json")) as f:
        known = {k: v for k, v in json.load(f).items() if not k.startswith("_")}
    spec_by = {s["machine"]: s for _, s in bp.specs()}
    return bp.index_rows(triage, known, spec_by)


def undecided(row):
    return row["st"] in ("open", "cryptid", "pr")


def counts(rows):
    on_list = set(open(os.path.join(HERE, "BB6_holdouts_465.txt")).read().split())
    und = [r for r in rows if undecided(r)]
    dec = [r for r in rows if not undecided(r)]
    return {
        "total": len(rows),
        "list": len(on_list),
        "decided": len(dec),
        "undecided": len(und),
        "undecided_on_list": sum(r["m"] in on_list for r in und),
        "decided_here": sum(r["st"] in ("here", "computed") for r in dec),
        "decided_outside": sum(r["st"] not in ("here", "computed") for r in dec),
        "halts": sum(r["dec"] == "halts" for r in dec),
        "nonhalting": sum(r["dec"] == "nonhalting" for r in dec),
    }


def git_date(folder):
    """The date of the first commit that set the folder's status.json decision, or '' (no git, or not committed)."""
    try:
        out = subprocess.run(["git", "log", "--format=%as", "--reverse", "-G", '"decision": "(halts|nonhalting)"',
                              "--", os.path.join(folder, "status.json")], cwd=REPO, capture_output=True, text=True,
                             timeout=60)
    except (OSError, subprocess.SubprocessError):
        return ""
    lines = out.stdout.split()
    return lines[0] if out.returncode == 0 and lines else ""


def person(who):
    """One name per person: 'Dahoas (Alex Havrilla)' is Alex Havrilla; our own pull requests are this repository."""
    if "fractal-geometry-explorer" in who or "this repository" in who:
        return "This repository"
    m = re.fullmatch(r"\S+ \((.+)\)", who)
    return re.sub(r",.*", "", m.group(1) if m else who).strip()


def proofs(row, ext, prs):
    """Every dated proof of the machine's verdict that we know of: (date, who, group, source)."""
    M, dec = row["m"], row["dec"]
    out = []
    for p in ext.get("prs", []):
        meta = prs.get(str(p["n"]), {})
        if p.get("claim") == dec and meta:
            who = person(meta["author"])
            grp = "here" if who == "This repository" else "busycoq"
            out.append((iso(meta["date"]), who, grp, f"busycoq PR {p['n']}"))
    g = ext.get("merged")
    if g and g.get("claim") == dec and not g.get("pr"):
        out.append((iso(g["date"]), "busycoq BB6 branch", "busycoq", "busycoq BB6 branch, commit " + g["commit"]))
    q = ext.get("merged_equivalence")
    if q:
        out.append((iso(q["date"]), "busycoq BB6 branch", "busycoq", f"busycoq PR {q['pr']} (equivalence)"))
    d = ext.get("deepmind")
    if d and d.get("kind") == dec:
        out.append((iso(d.get("date")) or "2026-11-12", d.get("author") or "DeepMind", "deepmind",
                    "DeepMind cryptids" + (f" PR {d['pr']}" if d.get("pr") else "")))
    x = ext.get("external_proof")
    if x and x.get("claim") == dec:
        out.append((iso(x["date"]), person(re.sub(r"\s*\(.*\)", "", x["by"])), "other", "outside repository"))
    w = ext.get("wiki_solved")
    if w and w.get("claim") == dec:
        out.append((iso(w["date"]), person(w["by"]), "other", "bbchallenge wiki"))
    return [p for p in out if p[0]]


def technique(row, ext, prs):
    """(code, basis) for the machine's proof."""
    M, dec = row["m"], row["dec"]
    if M in SURVEY_MACHINES:
        return SURVEY_MACHINES[M], "survey"
    nums = [p["n"] for p in ext.get("prs", []) if p.get("claim") == dec]
    if ext.get("merged", {}).get("pr"):
        nums.append(ext["merged"]["pr"])
    for n in nums:
        if n in SURVEY_PRS:
            return SURVEY_PRS[n], "survey"
    if ext.get("merged_equivalence"):
        return "EQ", "busycoq equivalence"
    texts = [prs.get(str(n), {}).get("title", "") for n in nums] + [row.get("sum", "")]
    for t in texts:
        for pat, code in KEYWORDS:
            if re.search(pat, t, re.I) and (code[0] != "N" or dec == "nonhalting"):
                return code, "keywords"
    return ("H" if dec == "halts" else "N"), "default"


def upstream(ext):
    g = ext.get("merged")
    if g:
        return {"merged": iso(g["date"]), "pr": g.get("pr"), "off_list": bool(bp.off_list(ext))}
    return {"merged": "", "pr": None, "off_list": bool(bp.off_list(ext))}


def build(old):
    rows = index_rows()
    E = bp.external()
    prs = E.get("prs", {})
    old_here = {d["m"]: d.get("here_date", "") for d in old.get("decisions", [])}
    decisions = []
    for r in rows:
        if undecided(r):
            continue
        ext = E["machines"].get(r["m"], {})
        ps = proofs(r, ext, prs)
        here_date = ""
        if r["st"] in ("here", "computed"):
            here_date = old_here.get(r["m"]) or git_date(r["f"])
            if here_date:
                ps.append((here_date, "This repository", "here",
                           "Lean here" if r["st"] == "here" else "trusted computation here"))
        ps.sort()
        first = ps[0] if ps else ("", "", "here" if r["st"] in ("here", "computed") else "other", "")
        code, basis = technique(r, ext, prs)
        decisions.append({
            "m": r["m"], "v": r["dec"], "st": r["st"], "p": r["p"],
            "date": first[0], "who": first[1], "group": first[2], "src": first[3],
            "also": [[d, w, g, s] for d, w, g, s in ps[1:]],
            "here_date": here_date,
            "tech": code, "basis": basis,
            "up": upstream(ext),
        })
    decisions.sort(key=lambda d: (d["date"] or "9999", d["m"]))
    return {
        "_source": "holdouts/progress.py: written from every status.json, external.json and triage.json; do not edit.",
        "asof": E.get("asof", ""),
        "counts": counts(rows),
        "groups": GROUPS,
        "techniques": TECHNIQUES,
        "decisions": decisions,
    }


def dump(obj):
    return json.dumps(obj, indent=1, ensure_ascii=False) + "\n"


def marker_files():
    for root, dirs, files in os.walk(REPO):
        dirs[:] = [d for d in dirs if d not in SKIP_DIRS]
        for f in files:
            if f.endswith((".md", ".html")):
                p = os.path.join(root, f)
                try:
                    with open(p, encoding="utf-8") as fh:
                        text = fh.read()
                except (UnicodeDecodeError, OSError):
                    continue
                if "<!-- n:" in text:
                    yield p, text


def fill(text, c):
    def sub(m):
        if m.group(2) not in c:
            raise KeyError(f"unknown count {m.group(2)!r} (known: {', '.join(c)})")
        return f"{m.group(1)}{c[m.group(2)]:,}{m.group(4)}"
    return MARK.sub(sub, text)


def page(data):
    c = data["counts"]
    blob = json.dumps({k: data[k] for k in ("asof", "counts", "groups", "techniques", "decisions")},
                      separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    return PAGE_HTML.replace("__DATA__", blob).replace("__ASOF__", html.escape(data["asof"])) \
        .replace("__DECIDED__", f"{c['decided']:,}").replace("__UNDECIDED__", f"{c['undecided']:,}") \
        .replace("__TOTAL__", f"{c['total']:,}")


def main(argv):
    old = {}
    if os.path.exists(OUT):
        with open(OUT) as f:
            old = json.load(f)
    if "--page" in argv:
        os.makedirs(os.path.dirname(PAGE), exist_ok=True)
        with open(PAGE, "w") as f:
            f.write(page(old))
        return 0
    data = build(old)
    stale = []
    if dump(data) != dump(old):
        stale.append(os.path.relpath(OUT, REPO))
        if "--check" not in argv:
            with open(OUT, "w") as f:
                f.write(dump(data))
    for p, text in marker_files():
        new = fill(text, data["counts"])
        if new != text:
            stale.append(os.path.relpath(p, REPO))
            if "--check" not in argv:
                with open(p, "w", encoding="utf-8") as f:
                    f.write(new)
    if "--check" in argv:
        if stale:
            print("out of date (run python3 holdouts/progress.py):", ", ".join(stale))
            return 1
        return 0
    print("counts:", data["counts"])
    print("updated:", ", ".join(stale) if stale else "nothing")
    return 0


PAGE_HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Progress on the BB(6) holdouts</title>
<meta name="description" content="How the 608 BB(6) holdouts have been decided over time: when, by whom (this repository, busycoq contributors, DeepMind) and with which proof technique.">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Atkinson+Hyperlegible:ital,wght@0,400;0,700;1,400&family=Martian+Mono:wght@400;500;700&display=swap">
<style>
:root {
  --paper:#EEF1F5;--surface:#FFFFFF;--ink:#142033;--muted:#5A6679;--rule:#D0D8E2;--link:#2B59CF;
  --g-here:#1C7A4D;--g-busycoq:#2350A8;--g-deepmind:#7A4FB5;--g-other:#B4541A;--open:#8A93A3;
  --font-display:"Martian Mono",ui-monospace,"SFMono-Regular",Menlo,Consolas,monospace;
  --font-body:"Atkinson Hyperlegible",system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;
  --r:6px;color-scheme:light}
@media (prefers-color-scheme: dark){:root{
  --paper:#0E131A;--surface:#161E29;--ink:#E5EBF3;--muted:#95A2B4;--rule:#2B3644;--link:#7C9DFF;
  --g-here:#5CC893;--g-busycoq:#8FB0F0;--g-deepmind:#B99CF0;--g-other:#F0935C;--open:#6C7686;color-scheme:dark}}
*{box-sizing:border-box}
body{margin:0;background:var(--paper);color:var(--ink);font:16px/1.5 var(--font-body)}
a{color:var(--link)}
.wrap{max-width:1120px;margin:0 auto;padding:24px 20px 60px}
h1{font:700 1.5rem/1.25 var(--font-display);margin:0 0 6px}
h2{font:700 1.05rem/1.3 var(--font-display);margin:34px 0 10px}
.crumb{font-size:.88rem;color:var(--muted);margin-bottom:14px}
.lede{max-width:78ch}
.tiles{display:grid;grid-template-columns:repeat(auto-fit,minmax(170px,1fr));gap:10px;margin:18px 0}
.tile{background:var(--surface);border:1px solid var(--rule);border-radius:var(--r);padding:12px 14px}
.tile b{display:block;font:700 1.6rem/1.1 var(--font-display)}
.tile span{font-size:.88rem;color:var(--muted)}
.panel{background:var(--surface);border:1px solid var(--rule);border-radius:var(--r);padding:14px}
.legend{display:flex;flex-wrap:wrap;gap:6px 16px;font-size:.88rem;margin:4px 0 8px}
.legend i{display:inline-block;width:11px;height:11px;border-radius:2px;margin-right:6px;vertical-align:-1px}
svg text{fill:var(--muted);font:12px var(--font-body)}
.bars{display:grid;grid-template-columns:minmax(180px,22ch) 1fr 3.5em;gap:6px 10px;align-items:center;font-size:.92rem}
.bar{height:14px;display:flex;border-radius:3px;overflow:hidden;background:var(--paper)}
.bar span{height:100%}
.num{text-align:right;font-variant-numeric:tabular-nums}
.ctl{display:flex;flex-wrap:wrap;gap:8px;margin:8px 0 10px;font-size:.92rem}
select{max-width:280px}
select,input{font:inherit;padding:4px 6px;border:1px solid var(--rule);border-radius:4px;background:var(--surface);color:var(--ink)}
table{border-collapse:collapse;width:100%;font-size:.88rem}
th,td{text-align:left;padding:5px 8px;border-bottom:1px solid var(--rule);vertical-align:top}
th{cursor:pointer;user-select:none;white-space:nowrap}
td code{font-family:var(--font-display);font-size:.78rem;word-break:break-all}
.dot{display:inline-block;width:9px;height:9px;border-radius:50%;margin-right:5px}
.muted{color:var(--muted)}
.tw{overflow-x:auto}
footer{margin-top:30px;font-size:.88rem;color:var(--muted)}
</style>
</head>
<body>
<main class="wrap">
<div class="crumb"><a href="../index.html">Busy Beaver Explorer</a> / <a href="index.html">holdouts</a> / progress</div>
<h1>Progress on the BB(6) holdouts</h1>
<p class="lede">Of the __TOTAL__ machines on bbchallenge's list of 30 October 2026, __DECIDED__ are decided and __UNDECIDED__ are not.
A machine counts as decided when there is a proof of its verdict that this repository wrote or checked, or that was
merged into busycoq and compiled here. The chart dates each decision by the first proof we know of: the day a busycoq
pull request was opened, DeepMind's file was published, or this repository's ledger first recorded it. Outside data as
read on __ASOF__. The same numbers appear in every README of the repository, written by
<code>holdouts/progress.py</code>.</p>

<div class="tiles" id="tiles"></div>

<h2>Decisions over time</h2>
<div class="panel">
 <div class="ctl"><label>Colour by <select id="by"><option value="group">who proved it first</option><option value="v">verdict</option></select></label></div>
 <div class="legend" id="legend"></div>
 <svg id="chart" width="100%" viewBox="0 0 1000 300" role="img" aria-label="Cumulative number of decided holdouts by date"></svg>
</div>

<h2>Who decided them</h2>
<div class="panel"><div class="legend" id="who-legend"></div><div class="bars" id="who"></div>
<p class="muted" style="margin:10px 0 0;font-size:.88rem">Credit for the first proof only; later proofs of the same machine are listed in the table below. "busycoq BB6 branch" is a proof merged there without a pull request on record.</p></div>

<h2>By technique</h2>
<div class="panel"><div class="bars" id="tech"></div>
<p class="muted" style="margin:10px 0 0;font-size:.88rem">Shapes H1 to N5 are those of the
<a href="https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/holdouts/recent-proofs/technique-survey-nov26.md">technique survey of 26 November</a>,
read from its own table of pull requests; other rows were classified from keywords in the pull request title or the
machine's summary, or fall in a generic class. The table below says which, per machine.</p></div>

<h2>Every decision</h2>
<div class="ctl">
 <select id="fg"><option value="">everyone</option></select>
 <select id="ft"><option value="">every technique</option></select>
 <select id="fv"><option value="">both verdicts</option><option value="halts">halts</option><option value="nonhalting">never halts</option></select>
 <select id="fu"><option value="">upstream or not</option><option value="y">accepted upstream</option><option value="n">not merged upstream</option></select>
 <input id="fq" placeholder="machine contains…" size="22">
 <span class="muted" id="cnt"></span>
</div>
<div class="tw"><table><thead><tr>
 <th data-k="date">first proof</th><th data-k="m">machine</th><th data-k="v">verdict</th><th data-k="who">first proved by</th>
 <th data-k="tech">technique</th><th data-k="upd">upstream</th></tr></thead><tbody id="rows"></tbody></table></div>
<footer>Built from <a href="https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/holdouts/progress.json">holdouts/progress.json</a>.
Each machine links to its proof-status page, which lists every proof and what it rests on.</footer>
</main>
<script>
const D = __DATA__;
const C = D.counts, ds = D.decisions;
const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const GCOL = g => css("--g-" + g);
const VCOL = {halts: css("--g-other"), nonhalting: css("--g-busycoq")};
const VNAME = {halts: "halts", nonhalting: "never halts"};
const el = (t, a = {}, ...k) => { const e = document.createElement(t); for (const [x, y] of Object.entries(a)) e.setAttribute(x, y); for (const c of k) e.append(c); return e; };
const fmt = n => n.toLocaleString("en-US");
const tiles = [[C.decided, "decided of " + fmt(C.total)], [C.undecided, "undecided (" + fmt(C.undecided_on_list) + " still on the " + fmt(C.list) + " list)"],
  [C.halts, "proved to halt"], [C.nonhalting, "proved never to halt"], [C.decided_here, "decided in this repository's ledger"]];
for (const [n, s] of tiles) document.getElementById("tiles").append(el("div", {class: "tile"}, el("b", {}, fmt(n)), el("span", {}, s)));

function chart() {
  const by = document.getElementById("by").value;
  const keys = by === "group" ? Object.keys(D.groups) : ["nonhalting", "halts"];
  const name = k => by === "group" ? D.groups[k] : VNAME[k];
  const col = k => by === "group" ? GCOL(k) : VCOL[k];
  const dated = ds.filter(d => d.date);
  const days = [...new Set(dated.map(d => d.date))].sort();
  const t0 = new Date(days[0]), t1 = new Date(D.asof ? Date.parse(D.asof) || Date.now() : Date.now());
  const W = 1000, H = 300, L = 46, R = 12, T = 10, B = 30;
  const x = t => L + (W - L - R) * (new Date(t) - t0) / Math.max(1, t1 - t0);
  const y = n => H - B - (H - B - T) * n / Math.max(1, dated.length);
  const svg = document.getElementById("chart"); svg.innerHTML = "";
  const NS = "http://www.w3.org/2000/svg", s = (t, a) => { const e = document.createElementNS(NS, t); for (const [k, v] of Object.entries(a)) e.setAttribute(k, v); svg.append(e); return e; };
  for (let i = 0; i <= 4; i++) { const n = Math.round(dated.length * i / 4); s("line", {x1: L, x2: W - R, y1: y(n), y2: y(n), stroke: css("--rule")}); s("text", {x: L - 6, y: y(n) + 4, "text-anchor": "end"}).textContent = n; }
  for (let d = new Date(t0); d <= t1; d.setDate(d.getDate() + 1)) if (d.getDate() === 1 || d.getDate() === 15) {
    const iso = d.toISOString().slice(0, 10); s("text", {x: x(iso), y: H - 10, "text-anchor": "middle"}).textContent = d.toLocaleDateString("en-GB", {day: "numeric", month: "short"});
    s("line", {x1: x(iso), x2: x(iso), y1: H - B, y2: H - B + 4, stroke: css("--rule")}); }
  // stacked step areas, bottom to top in key order
  const cum = {}; keys.forEach(k => cum[k] = 0);
  const pts = days.map(day => { for (const d of dated) if (d.date === day) cum[by === "group" ? d.group : d.v]++; return [day, {...cum}]; });
  pts.push([t1.toISOString().slice(0, 10), {...cum}]);
  let below = pts.map(() => 0);
  for (const k of keys) {
    const top = pts.map((p, i) => below[i] + p[1][k]);
    let dpath = "", prev = null;
    pts.forEach((p, i) => { const X = x(p[0]); dpath += (i ? `L${X},${y(prev)}` : `M${X},${y(below[0])}`) + `L${X},${y(top[i])}`; prev = top[i]; });
    for (let i = pts.length - 1; i >= 0; i--) { dpath += `L${x(pts[i][0])},${y(below[i])}`; if (i) dpath += `L${x(pts[i][0])},${y(below[i - 1])}`; }
    const a = s("path", {d: dpath + "Z", fill: col(k), "fill-opacity": .85}); a.append(Object.assign(document.createElementNS(NS, "title"), {textContent: name(k) + ": " + pts[pts.length - 1][1][k]}));
    below = top;
  }
  const lg = document.getElementById("legend"); lg.innerHTML = "";
  for (const k of keys) lg.append(el("span", {}, el("i", {style: "background:" + col(k)}), name(k) + " (" + fmt(ds.filter(d => (by === "group" ? d.group : d.v) === k).length) + ")"));
  const nd = ds.length - dated.length; if (nd) lg.append(el("span", {class: "muted"}, nd + " undated, not drawn"));
}
document.getElementById("by").onchange = chart; chart();

function bars(id, keyf, names, colf) {
  const box = document.getElementById(id), tally = {};
  for (const d of ds) { const k = keyf(d); (tally[k] ??= {n: 0, g: {}}).n++; tally[k].g[d.group] = (tally[k].g[d.group] || 0) + 1; }
  const max = Math.max(...Object.values(tally).map(t => t.n));
  for (const [k, t] of Object.entries(tally).sort((a, b) => b[1].n - a[1].n)) {
    const bar = el("div", {class: "bar"});
    for (const g of Object.keys(D.groups)) if (t.g[g]) bar.append(el("span", {style: `width:${100 * t.g[g] / max}%;background:${GCOL(g)}`, title: D.groups[g] + ": " + t.g[g]}));
    box.append(el("div", {}, names(k)), bar, el("div", {class: "num"}, fmt(t.n)));
  }
}
bars("who", d => d.who, k => el("span", {}, k));
bars("tech", d => d.tech, k => el("span", {}, (/^[HN][0-9]$/.test(k) ? k + ": " : "") + D.techniques[k]));
const lw = document.getElementById("who-legend");
for (const [g, name] of Object.entries(D.groups)) lw.append(el("span", {}, el("i", {style: "background:" + GCOL(g)}), name));

const fg = document.getElementById("fg"), ft = document.getElementById("ft");
for (const [k, v] of Object.entries(D.groups)) fg.append(el("option", {value: k}, v));
for (const k of [...new Set(ds.map(d => d.tech))].sort()) ft.append(el("option", {value: k}, D.techniques[k]));
const BASIS = {survey: "from the technique survey's table", "busycoq equivalence": "a merged busycoq equivalence", keywords: "classified from keywords in the PR title or summary", default: "generic class: not classified"};
let sortk = "date", sortd = 1;
function upText(d) { const u = d.up; if (u.merged) return "merged " + u.merged + (u.pr ? " (PR " + u.pr + ")" : "") + (u.off_list ? "; off the 465 list" : ""); return u.off_list ? "off the 465 list" : "not merged"; }
function render() {
  const g = fg.value, t = ft.value, v = document.getElementById("fv").value, u = document.getElementById("fu").value, q = document.getElementById("fq").value.trim();
  const rows = ds.filter(d => (!g || d.group === g) && (!t || d.tech === t) && (!v || d.v === v) && (!u || (u === "y") === !!d.up.merged) && (!q || d.m.includes(q)));
  const key = d => sortk === "upd" ? (d.up.merged || "~") : (d[sortk] || "~");
  rows.sort((a, b) => key(a) < key(b) ? -sortd : key(a) > key(b) ? sortd : 0);
  const tb = document.getElementById("rows"); tb.innerHTML = "";
  for (const d of rows) {
    const also = d.also.length ? el("div", {class: "muted"}, "also: " + d.also.map(a => a[1] + " (" + a[0] + ")").join(", ")) : "";
    tb.append(el("tr", {},
      el("td", {}, d.date || "not recorded"),
      el("td", {}, el("a", {href: d.p}, el("code", {}, d.m))),
      el("td", {}, VNAME[d.v]),
      el("td", {}, el("span", {class: "dot", style: "background:" + GCOL(d.group)}), d.who, el("div", {class: "muted"}, d.src), also),
      el("td", {title: BASIS[d.basis] || ""}, D.techniques[d.tech], el("div", {class: "muted"}, BASIS[d.basis] || "")),
      el("td", {}, upText(d))));
  }
  document.getElementById("cnt").textContent = fmt(rows.length) + " of " + fmt(ds.length) + " decisions";
}
for (const id of ["fg", "ft", "fv", "fu"]) document.getElementById(id).onchange = render;
document.getElementById("fq").oninput = render;
document.querySelectorAll("th[data-k]").forEach(th => th.onclick = () => { const k = th.dataset.k; sortd = k === sortk ? -sortd : 1; sortk = k; render(); });
render();
</script>
</body>
</html>
"""

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
