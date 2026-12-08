#!/usr/bin/env python3
"""Write pages/holdouts/board.html: one filterable table of every undecided holdout.

It joins what the repository already records about each machine:

  holdouts/ranking.json         stage, family, score, the next step (written by rank.py, run just before this)
  status.json "halting_odds"    heuristic odds, outlook, route and halting target (tools/halting-odds)
  holdouts/one_lemma_away.json  the one-lemma board: tier, question title and condition
  holdouts/recent.json, recent.d/*.json and status.json "asof"   when the machine last changed

The page is not committed (it is in .gitignore); build_pages.py --index-only calls build() on main, like ranking.html.
    python3 holdouts/board_page.py        # after python3 holdouts/rank.py
"""
import glob
import html
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PAGES = os.path.join(ROOT, "pages", "holdouts")
MONTHS = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October",
          "November", "December"]


def iso(asof):
    m = re.search(r"(\d{1,2}) (" + "|".join(MONTHS) + r") (\d{4})", asof or "")
    return f"{m.group(3)}-{MONTHS.index(m.group(2)) + 1:02d}-{int(m.group(1)):02d}" if m else ""


def clip(s, n):
    s = re.sub(r"<sup>(.*?)</sup>", r"^\1", s or "")  # 10<sup>7</sup> -> 10^7, not 107
    s = re.sub(r"<[^>]+>", "", s)
    s = html.unescape(s)
    return s if len(s) <= n else s[:n - 1].rstrip() + "…"


def load():
    with open(os.path.join(HERE, "ranking.json")) as f:
        rk = json.load(f)
    with open(os.path.join(HERE, "one_lemma_away.json")) as f:
        board = json.load(f)
    import one_lemma_board  # noqa: E402  (its @F05 expansion and status reader)
    st = one_lemma_board.statuses()

    entries, on = [], {}
    for e in board["entries"]:
        ms = []
        for m in e["machines"]:
            ms.extend(one_lemma_board.f05(st) if m == "@F05" else [m])
        i = len(entries)
        entries.append([e["tier"], e["title"], clip(e.get("condition"), 600), clip(e.get("proved"), 400),
                        clip(e.get("evidence"), 400), len(set(ms))])
        for m in ms:
            on.setdefault(m, []).append(i)

    import build_overview  # noqa: E402
    from build_pages import STUDIED_PAGES as STUDIED  # noqa: E402  (bb6-* folders publish under another name)
    _, rec = build_overview.recent_entries()
    last, nres = {}, {}
    for e in rec:  # newest first
        for m in e.get("machines", []):
            last.setdefault(m, (e.get("date", ""), clip(e.get("title"), 180)))
            nres[m] = nres.get(m, 0) + 1

    fams, rows = {}, []
    for x in rk["machines"]:
        m = x["m"]
        fams[x["fam"]] = x.get("famname", "")
        s = st.get(m, ({}, None))
        page = ""  # "" = <m>/explainer.html; otherwise the path (none if no page)
        base = os.path.basename(s[1]) if s[1] is not None else ""
        if base in STUDIED:
            page = STUDIED[base][1]
        elif not os.path.exists(os.path.join(PAGES, base, "explainer.html")):
            page = base + "/proof-status.html" if os.path.exists(os.path.join(PAGES, base, "proof-status.html")) else "-"
        o = x.get("odds") or {}
        sd = iso(s[0].get("asof", ""))
        ld, lt = last.get(m, ("", ""))
        rows.append({
            "m": m, "f": x["fam"], "s": x["stage"], "sc": x["score"], "w": x["work"],
            "b": on.get(m, []),
            "o": [o.get("log10_p_ever"), o.get("p_ever", ""), o.get("p_hunt", ""), o.get("outlook", ""),
                  o.get("route", ""), o.get("target", ""), clip(o.get("model"), 300)] if o else None,
            "d": max(sd, ld), "pd": sd, "ld": ld, "lt": lt, "n": nres.get(m, 0),
        })
        if page:
            rows[-1]["u"] = page
    stages = {k: v["label"] for k, v in rk["stages"].items()}
    return {"rows": rows, "E": entries, "F": fams, "S": stages, "T": board["tiers"],
            "asof": rk.get("asof", ""), "basof": board.get("asof", "")}


def build():
    data = load()
    js = json.dumps(data, separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    n = len(data["rows"])
    nb = sum(1 for r in data["rows"] if r["b"])
    no = sum(1 for r in data["rows"] if r["o"])
    os.makedirs(PAGES, exist_ok=True)
    with open(os.path.join(PAGES, "board.html"), "w") as f:
        f.write(PAGE.replace("__N__", str(n)).replace("__NB__", str(nb)).replace("__NO__", str(no))
                .replace("__DATA__", js))
    return n


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Holdout board: every open BB(6) machine, its question and its odds</title>
<meta name="description" content="One filterable table of the __N__ undecided BB(6) holdouts: the one-lemma board tier and question, the heuristic halting odds, the route to a decision and when each machine last changed.">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Atkinson+Hyperlegible:ital,wght@0,400;0,700;1,400&family=Martian+Mono:wght@400;500;700&display=swap">
<style>
:root {
  --paper: #EEF1F5; --surface: #FFFFFF; --ink: #142033; --muted: #5A6679; --rule: #D0D8E2; --link: #2B59CF;
  --kernel: #1F7A4D; --kernel-bg: #E2F3EA; --native: #8A5A00; --native-bg: #FBF0D9;
  --comp: #5B3FB8; --comp-bg: #ECE7FA; --heur: #3D5A80; --heur-bg: #E3EAF3; --open: #B3261E; --open-bg: #FBE6E4;
  --grid: #DDE3EA;
  --font-display: "Martian Mono", ui-monospace, "SFMono-Regular", Menlo, Consolas, monospace;
  --font-body: "Atkinson Hyperlegible", system-ui, -apple-system, "Segoe UI", Roboto, sans-serif;
  --r: 6px; color-scheme: light;
}
@media (prefers-color-scheme: dark) {
  :root {
    --paper: #0E131A; --surface: #161E29; --ink: #E5EBF3; --muted: #95A2B4; --rule: #2B3644; --link: #7C9DFF;
    --kernel: #6FD3A0; --kernel-bg: #15301F; --native: #F0C060; --native-bg: #33280F;
    --comp: #B9A6F5; --comp-bg: #251C42; --heur: #9DB8DA; --heur-bg: #1B2838; --open: #FF8A80; --open-bg: #3A1714;
    --grid: #263140; color-scheme: dark;
  }
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--paper); color: var(--ink); font-family: var(--font-body); font-size: 16px; line-height: 1.55; }
.wrap { max-width: 1280px; margin: 0 auto; padding: 36px 16px 56px; display: grid; gap: 28px; }
h1, h2 { font-family: var(--font-display); margin: 0; letter-spacing: -0.01em; text-wrap: balance; }
h1 { font-size: clamp(1.4rem, 3vw, 2rem); line-height: 1.2; }
h2 { font-size: 1rem; }
p { margin: 0; }
a { color: var(--link); }
code, .mono { font-family: var(--font-display); font-size: 0.74rem; overflow-wrap: anywhere; }
.top { display: grid; gap: 10px; max-width: 80ch; }
.crumb { font-size: 0.9rem; }
.small { font-size: 0.85rem; color: var(--muted); }
.cards { display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: 10px; }
.card { background: var(--surface); border: 1px solid var(--rule); border-radius: var(--r); padding: 10px 14px; cursor: pointer; text-align: left; font: inherit; color: inherit; }
.card:hover { border-color: var(--link); }
.card[aria-pressed=true] { border-color: var(--link); box-shadow: inset 0 0 0 1px var(--link); }
.card .big { font-family: var(--font-display); font-size: 1.35rem; font-weight: 700; display: block; }
.card .lab { font-size: 0.82rem; color: var(--muted); }
.panel { background: var(--surface); border: 1px solid var(--rule); border-radius: var(--r); padding: 14px; display: grid; gap: 12px; min-width: 0; }
.controls { display: flex; flex-wrap: wrap; gap: 8px 14px; align-items: center; }
.controls label { font-size: 0.85rem; color: var(--muted); display: inline-flex; gap: 6px; align-items: center; }
select { max-width: 22rem; }
select, input, button { font: inherit; font-size: 0.85rem; color: var(--ink); background: var(--paper); border: 1px solid var(--rule); border-radius: var(--r); padding: 4px 8px; }
input[type=search] { min-width: 16rem; }
button { cursor: pointer; background: var(--surface); }
.scroll { overflow-x: auto; }
table { border-collapse: collapse; width: 100%; font-size: 0.86rem; }
th, td { text-align: left; padding: 6px 8px; border-bottom: 1px solid var(--rule); vertical-align: top; }
th { font-family: var(--font-display); font-size: 0.68rem; font-weight: 500; color: var(--muted); white-space: nowrap; cursor: pointer; user-select: none; position: sticky; top: 0; background: var(--surface); }
th[aria-sort=ascending]::after { content: " ▲"; } th[aria-sort=descending]::after { content: " ▼"; }
tr.row { cursor: pointer; } tr.row:hover td { background: var(--paper); }
tr.det td { background: var(--paper); font-size: 0.86rem; }
.det-grid { display: grid; gap: 8px; max-width: 110ch; }
td.num { font-family: var(--font-display); font-size: 0.74rem; white-space: nowrap; font-variant-numeric: tabular-nums; }
.tag { display: inline-block; font-family: var(--font-display); font-size: 0.64rem; font-weight: 500; padding: 1px 7px; border-radius: 999px; white-space: nowrap; }
.t-lemma { color: var(--kernel); background: var(--kernel-bg); } .t-pair { color: var(--comp); background: var(--comp-bg); }
.t-orbit { color: var(--native); background: var(--native-bg); } .t-nearly { color: var(--heur); background: var(--heur-bg); }
.o-halt { color: var(--open); background: var(--open-bg); } .o-mid { color: var(--native); background: var(--native-bg); }
.o-low { color: var(--kernel); background: var(--kernel-bg); } .o-unk { color: var(--muted); background: var(--grid); }
.bar { display: inline-block; height: 8px; border-radius: 2px; background: var(--native); vertical-align: 0; margin-right: 6px; min-width: 2px; }
.m { font-family: var(--font-display); font-size: 0.72rem; white-space: nowrap; }
.q { min-width: 22ch; }
footer { font-size: 0.85rem; color: var(--muted); display: grid; gap: 6px; }
</style>
</head>
<body>
<main class="wrap">
<header class="top">
  <p class="crumb"><a href="../index.html">Busy Beaver Explorer</a> / <a href="index.html">holdouts</a> / board</p>
  <h1>The holdout board: every open machine, its question and its odds</h1>
  <p>All __N__ undecided BB(6) holdouts in one table. For each machine: the one-lemma board tier and the single
  condition that would settle it (__NB__ machines), the heuristic halting odds of its proved map (__NO__ machines),
  how far the work has got, and when the machine last changed. Click a row for the condition, the model behind the odds
  and the next step. Pick a card to filter, or combine the menus.</p>
  <p class="small">Odds are a random model of each map evaluated at the deepest point checked: a heuristic, never a
  result (<a href="https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/main/tools/halting-odds">tools/halting-odds</a>).
  The stage and score come from the <a href="ranking.html">ranking</a>; the tiers from
  <a href="https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/holdouts/ONE_LEMMA_AWAY.md">ONE_LEMMA_AWAY.md</a>.
  Why the orbit tier resists every residue argument: <a href="collatz-hard.html">why these are Collatz-hard</a>.</p>
</header>

<section class="cards" id="cards" aria-label="Quick filters"></section>

<section class="panel">
  <div class="controls">
    <label>Search <input type="search" id="q" placeholder="machine, family, words in the question"></label>
    <label>Board tier <select id="ftier"></select></label>
    <label>Outlook <select id="fout"></select></label>
    <label>Route <select id="froute"></select></label>
    <label>Halt needs <select id="ftarget"></select></label>
    <label>Stage <select id="fstage"></select></label>
    <label>Family <select id="ffam"></select></label>
    <label>Changed since <input type="date" id="fdate"></label>
    <button id="reset">Reset</button>
  </div>
  <p class="small" id="count"></p>
  <div class="scroll"><table>
    <thead><tr>
      <th data-k="m">Machine</th><th data-k="f">Family</th><th data-k="tier">Board</th><th data-k="q">Question</th>
      <th data-k="lp">Halting odds</th><th data-k="out">Outlook</th><th data-k="rt">Route</th><th data-k="tg">Halt needs</th>
      <th data-k="s">Stage</th><th data-k="d">Last change</th>
    </tr></thead>
    <tbody id="rows"></tbody>
  </table></div>
</section>

<footer>
  <p>Built on every push to main by <code>holdouts/board_page.py</code> from <code>holdouts/ranking.json</code>,
  the <code>halting_odds</code> field of each <code>status.json</code>, <code>holdouts/one_lemma_away.json</code> and the
  dated results in <code>holdouts/recent.d/</code>. "Last change" is the later of the newest dated result naming the
  machine and its page's "status as of" date.</p>
</footer>
</main>
<script>
const D = __DATA__;
const esc = s => String(s ?? "").replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));
const TORD = {lemma: 0, pair: 1, orbit: 2, nearly: 3};
const TNAME = {lemma: "lemma", pair: "pair", orbit: "orbit", nearly: "nearly"};
const ONAME = {"halt-found": "halt found", "probably-halts-reachable": "probably halts, reachable",
  "probably-halts-unreachable": "probably halts, out of reach", "coin-unreachable": "coin, out of reach",
  "unlikely": "unlikely", "negligible": "negligible", "unknown": "no model"};
const OCLS = {"halt-found": "o-halt", "probably-halts-reachable": "o-halt", "probably-halts-unreachable": "o-mid",
  "coin-unreachable": "o-mid", "unlikely": "o-low", "negligible": "o-low", "unknown": "o-unk"};
const RNAME = {verify: "verify the halt", hunt: "halt hunt", neither: "neither (out of reach)", proof: "proof only",
  model: "work out the model", decode: "decode first"};
const GNAME = {power: "a residue (power of 2)", exact: "an exact coincidence", walk: "a walk back to 0",
  coin: "a coin per epoch", word: "a halting word", unknown: "unknown"};

// derived fields per row
for (const r of D.rows) {
  const ts = r.b.map(i => D.E[i][0]);
  r.tier = ts.length ? ts.sort((a, b) => TORD[a] - TORD[b])[0] : "";
  r.q = r.b.map(i => D.E[i][1]).join(" · ");
  r.lp = r.o && r.o[0] !== null && r.o[0] !== undefined ? r.o[0] : null;
  r.out = r.o ? r.o[3] : ""; r.rt = r.o ? r.o[4] : ""; r.tg = r.o ? r.o[5] : "";
  r.href = r.u === undefined ? r.m + "/explainer.html" : (r.u === "-" ? "" : r.u);
  r.hay = [r.m, r.f, D.F[r.f], r.q, r.lt, r.o ? r.o[6] : "", ...r.b.map(i => D.E[i][2])].join(" ").toLowerCase();
}

const S = {q: "", tier: "", out: "", rt: "", tg: "", s: "", f: "", date: "", card: ""};
let sortK = "default", sortDir = 1;

function fill(id, opts) {
  const el = document.getElementById(id);
  el.innerHTML = opts.map(([v, t]) => `<option value="${esc(v)}">${esc(t)}</option>`).join("");
}
const count = (pred) => D.rows.filter(pred).length;
fill("ftier", [["", "any"], ["*", "on the board"], ["-", "not on the board"],
  ...Object.keys(TORD).map(t => [t, `${TNAME[t]} (${count(r => r.b.some(i => D.E[i][0] === t))})`])]);
fill("fout", [["", "any"], ["*", "has odds"], ...Object.keys(ONAME).map(k => [k, `${ONAME[k]} (${count(r => r.out === k)})`]).filter(x => !x[1].endsWith("(0)"))]);
fill("froute", [["", "any"], ...Object.keys(RNAME).map(k => [k, `${RNAME[k]} (${count(r => r.rt === k)})`]).filter(x => !x[1].endsWith("(0)"))]);
fill("ftarget", [["", "any"], ...Object.keys(GNAME).map(k => [k, `${GNAME[k]} (${count(r => r.tg === k)})`]).filter(x => !x[1].endsWith("(0)"))]);
fill("fstage", [["", "any"], ...Object.keys(D.S).map(k => [k, `${D.S[k]} (${count(r => r.s === k)})`]).filter(x => !x[1].endsWith("(0)"))]);
fill("ffam", [["", "any"], ...Object.keys(D.F).sort().map(k => [k, `${k} ${D.F[k]} (${count(r => r.f === k)})`])]);

const today = D.rows.reduce((a, r) => r.d > a ? r.d : a, "");
const daysBefore = (iso, n) => { const t = new Date(iso + "T00:00:00Z"); t.setUTCDate(t.getUTCDate() - n); return t.toISOString().slice(0, 10); };
const CARDS = [
  ["lemma", "structural lemma away", r => r.tier === "lemma"],
  ["orbit", "proved halts-iff orbit", r => r.tier === "orbit"],
  ["hunt", "a halt hunt pays", r => r.rt === "hunt" || r.rt === "verify"],
  ["likely", "probably halt", r => (r.out || "").startsWith("probably") || r.out === "halt-found"],
  ["decode", "not decoded yet", r => r.s === "decode"],
  ["stale", "unchanged for 2 weeks", r => r.d && r.d < daysBefore(today, 14)],
  ["fresh", "changed in the last 2 days", r => r.d >= daysBefore(today, 1)],
];
document.getElementById("cards").innerHTML = CARDS.map(([k, lab, p]) =>
  `<button class="card" data-c="${k}" aria-pressed="false"><span class="big">${count(p)}</span><span class="lab">${lab}</span></button>`).join("");
document.querySelectorAll(".card").forEach(b => b.onclick = () => {
  S.card = S.card === b.dataset.c ? "" : b.dataset.c;
  document.querySelectorAll(".card").forEach(x => x.setAttribute("aria-pressed", x.dataset.c === S.card));
  draw();
});

function pass(r) {
  if (S.q && !S.q.split(/\s+/).every(w => r.hay.includes(w))) return false;
  if (S.tier === "*" && !r.b.length) return false;
  if (S.tier === "-" && r.b.length) return false;
  if (S.tier && TORD[S.tier] !== undefined && !r.b.some(i => D.E[i][0] === S.tier)) return false;
  if (S.out === "*" && !r.o) return false;
  if (S.out && S.out !== "*" && r.out !== S.out) return false;
  if (S.rt && r.rt !== S.rt) return false;
  if (S.tg && r.tg !== S.tg) return false;
  if (S.s && r.s !== S.s) return false;
  if (S.f && r.f !== S.f) return false;
  if (S.date && !(r.d >= S.date)) return false;
  if (S.card) { const c = CARDS.find(x => x[0] === S.card); if (c && !c[2](r)) return false; }
  return true;
}
const SORD = Object.keys(D.S);
function key(r, k) {
  if (k === "default") return [r.tier ? TORD[r.tier] : 9, -r.sc];
  if (k === "tier") return [r.tier ? TORD[r.tier] : 9, r.q];
  if (k === "lp") return [r.lp === null ? -1e9 : r.lp];
  if (k === "s") return [SORD.indexOf(r.s), -r.sc];
  if (k === "d") return [r.d];
  return [r[k] || "~"];
}
function cmp(a, b) {
  const x = key(a, sortK), y = key(b, sortK);
  for (let i = 0; i < x.length; i++) { if (x[i] < y[i]) return -sortDir; if (x[i] > y[i]) return sortDir; }
  return a.m < b.m ? -1 : 1;
}
function oddsCell(r) {
  if (!r.o) return '<span class="small">no model</span>';
  const lp = r.lp, w = lp === null ? 0 : Math.max(2, 60 * Math.max(0, 1 + Math.max(lp, -300) / 300));
  return `${lp === null ? "" : `<span class="bar" style="width:${w.toFixed(0)}px" title="log10 P = ${lp}"></span>`}${esc(r.o[1])}`;
}
const tierTag = t => t ? `<span class="tag t-${t}">${TNAME[t]}</span>` : "";
const open = new Set();
// "where it stands" and "next step" come from ranking.json (published beside this page), fetched on first use
let RK = null, rkBusy = false;
function loadRK() {
  if (rkBusy) return; rkBusy = true;
  fetch("ranking.json").then(x => x.json()).then(j => { RK = {}; for (const x of j.machines) RK[x.m] = x; draw(); })
    .catch(() => { RK = {}; draw(); });
}
function detail(r) {
  const out = [];
  for (const i of r.b) {
    const [t, title, cond, proved, ev, n] = D.E[i];
    out.push(`<p>${tierTag(t)} <b>${esc(title)}</b>${n > 1 ? ` <span class="small">(covers ${n} machines)</span>` : ""}</p>`
      + `<p><b>Condition.</b> ${esc(cond)}</p>`
      + (proved ? `<p><b>Proved.</b> ${esc(proved)}</p>` : "") + (ev ? `<p><b>Evidence.</b> ${esc(ev)}</p>` : ""));
  }
  if (r.o) out.push(`<p><b>Odds.</b> ${esc(r.o[1])}; within 100× the compute so far: ${esc(r.o[2])}. ${esc(r.o[6])}</p>`);
  const k = RK && RK[r.m];
  if (k) {
    if (k.why) out.push(`<p><b>Where it stands.</b> ${esc(k.why)}</p>`);
    if (k.next) out.push(`<p><b>Next step.</b> ${esc(k.next)}</p>`);
  } else if (RK === null) { loadRK(); out.push(`<p class="small">Loading where it stands…</p>`); }
  if (r.lt) out.push(`<p><b>Latest result</b> (${esc(r.ld)}, ${r.n} in all): ${esc(r.lt)} <a href="recent.html">recent results</a></p>`);
  if (r.href) out.push(`<p><a href="${esc(r.href)}">Machine page</a> · <a href="https://bbchallenge.org/${esc(r.m)}">bbchallenge</a></p>`);
  return `<div class="det-grid">${out.join("")}</div>`;
}
function draw() {
  const rs = D.rows.filter(pass).sort(cmp);
  document.getElementById("count").textContent = `${rs.length} of ${D.rows.length} machines shown` +
    (sortK === "default" ? ", board tier first, then by ranking score" : "");
  document.getElementById("rows").innerHTML = rs.map(r =>
    `<tr class="row" data-m="${esc(r.m)}" aria-expanded="${open.has(r.m)}">`
    + `<td><span class="m">${r.href ? `<a href="${esc(r.href)}">${esc(r.m)}</a>` : esc(r.m)}</span></td>`
    + `<td title="${esc(D.F[r.f])}">${esc(r.f)}</td><td>${tierTag(r.tier)}</td><td class="q">${esc(r.q)}</td>`
    + `<td>${oddsCell(r)}</td><td>${r.out ? `<span class="tag ${OCLS[r.out] || "o-unk"}">${esc(ONAME[r.out] || r.out)}</span>` : ""}</td>`
    + `<td>${esc(RNAME[r.rt] || r.rt)}</td><td>${esc(GNAME[r.tg] || r.tg)}</td>`
    + `<td title="score ${r.sc}">${esc(D.S[r.s] || r.s)}</td><td class="num" title="latest result ${esc(r.ld || "none")}; page as of ${esc(r.pd || "?")}">${esc(r.d)}</td></tr>`
    + (open.has(r.m) ? `<tr class="det"><td colspan="10">${detail(r)}</td></tr>` : "")).join("");
  document.querySelectorAll("th").forEach(th => th.setAttribute("aria-sort", th.dataset.k === sortK ? (sortDir > 0 ? "ascending" : "descending") : "none"));
  save();
}
document.getElementById("rows").onclick = e => {
  if (e.target.closest("a")) return;
  const tr = e.target.closest("tr.row"); if (!tr) return;
  const m = tr.dataset.m; open.has(m) ? open.delete(m) : open.add(m); draw();
};
document.querySelectorAll("th").forEach(th => th.onclick = () => {
  const k = th.dataset.k;
  if (sortK === k) sortDir = -sortDir; else { sortK = k; sortDir = (k === "lp" || k === "d") ? -1 : 1; }
  draw();
});
const bind = (id, k) => { const el = document.getElementById(id); el.oninput = () => { S[k] = el.value.toLowerCase ? (k === "q" ? el.value.toLowerCase().trim() : el.value) : el.value; draw(); }; };
bind("q", "q"); bind("ftier", "tier"); bind("fout", "out"); bind("froute", "rt"); bind("ftarget", "tg");
bind("fstage", "s"); bind("ffam", "f"); bind("fdate", "date");
document.getElementById("reset").onclick = () => {
  for (const k in S) S[k] = ""; sortK = "default"; sortDir = 1; open.clear();
  ["q", "ftier", "fout", "froute", "ftarget", "fstage", "ffam", "fdate"].forEach(id => document.getElementById(id).value = "");
  document.querySelectorAll(".card").forEach(x => x.setAttribute("aria-pressed", "false"));
  draw();
};
// filters live in the URL hash, so a filtered view can be linked
const IDS = {q: "q", tier: "ftier", out: "fout", rt: "froute", tg: "ftarget", s: "fstage", f: "ffam", date: "fdate"};
function save() {
  const p = new URLSearchParams();
  for (const k in S) if (S[k]) p.set(k, S[k]);
  if (sortK !== "default") p.set("sort", (sortDir < 0 ? "-" : "") + sortK);
  const h = p.toString(); history.replaceState(null, "", h ? "#" + h : location.pathname);
}
(function restore() {
  const p = new URLSearchParams(location.hash.slice(1));
  for (const k in S) if (p.has(k)) { S[k] = p.get(k); if (IDS[k]) document.getElementById(IDS[k]).value = p.get(k); }
  if (S.card) document.querySelectorAll(".card").forEach(x => x.setAttribute("aria-pressed", x.dataset.c === S.card));
  const s = p.get("sort"); if (s) { sortDir = s.startsWith("-") ? -1 : 1; sortK = s.replace(/^-/, ""); }
  if (p.has("m")) { open.add(p.get("m")); }
})();
window.addEventListener("hashchange", () => location.reload());  // a link to another filtered view on this page
draw();
</script>
</body>
</html>
"""


if __name__ == "__main__":
    print(f"board.html: {build()} machines")
