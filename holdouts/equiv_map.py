"""Build pages/holdouts/equivalence-map.html: which holdouts share one halting question, as a graph and a count.

usage: python3 holdouts/equiv_map.py        (also run by build_pages.py, so the Pages workflow builds it on main)

Reads holdouts/equivalences.json (the relations of EQUIVALENCES.md: proved, one-way, conditional, parted, observed),
the evidence layers of related.json (same run, slowed copy, same tapes, same table), the current decision of every
holdout (the index rows of build_pages.py) and the newest decisions in recent.d. The page is not committed (see
.gitignore): it depends on every machine's status.json, like the index.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import build_pages as bp  # noqa: E402

OUT = os.path.join(bp.PAGES, "equivalence-map.html")
REPO_URL = "https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/main/"
TIES = ("proved", "conditional")


def load_relations():
    with open(os.path.join(HERE, "equivalences.json")) as f:
        return json.load(f)["relations"]


def related_layers():
    """related.json as plain edges {a, b, note} per layer."""
    with open(os.path.join(HERE, "related.json")) as f:
        r = json.load(f)
    lay = {"same_run": [], "slowed": [], "same_tapes": [], "same_table": []}
    for x in r["same_run"]:
        a, b = x["machines"]
        lay["same_run"].append({"a": a, "b": b, "note": f"same run for 10^7 steps, {x['differing_steps']} steps differ"})
    for x in r["slowed"]:
        lay["slowed"].append({"a": x["slow"], "b": x["fast"], "note": f"the first is a slowed copy of the second "
                                                                        f"({x['matches']:,} matching configurations in 10^7 steps)"})
    for x in r["same_tapes"]:
        a, b = x["machines"]
        lay["same_tapes"].append({"a": a, "b": b, "note": ("mirrored " if x.get("mirror") else "") +
                                  f"tapes shared {x['matches']:,} times in 10^7 steps"})
    for x in r["same_table"]:
        for mp in x["maps"]:
            lay["same_table"].append({"a": mp["from"], "b": mp["to"], "note": "same table, another start state" +
                                      (" (mirrored)" if mp.get("mirror") else "") + f", states {mp['states']}"})
    return lay


def index_rows():
    with open(os.path.join(HERE, "triage.json")) as f:
        triage = json.load(f)
    with open(os.path.join(HERE, "known.json")) as f:
        known = {k: v for k, v in json.load(f).items() if not k.startswith("_")}
    spec_by = {s["machine"]: s for _, s in bp.specs()}
    return bp.index_rows(triage, known, spec_by)


class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        self.p[self.find(a)] = self.find(b)

    def groups(self):
        g = {}
        for x in list(self.p):
            g.setdefault(self.find(x), []).append(x)
        return [sorted(v) for v in g.values() if len(v) > 1]


def count(rows, rels, layers):
    """The waterfall: holdouts, decided, open machines, then questions after each kind of tie (open machines only)."""
    open_ = {r["m"] for r in rows if r["dec"] == "open"}
    dec = {r["m"]: r["dec"] for r in rows}
    steps = [{"key": "all", "n": len(rows), "label": "holdouts on the list of 30 October 2026"}]
    nh = sum(1 for r in rows if r["dec"] == "nonhalting")
    hl = sum(1 for r in rows if r["dec"] == "halts")
    steps.append({"key": "decided", "n": len(open_), "minus": nh + hl,
                  "label": f"open machines ({nh} proved never to halt and {hl} proved to halt are taken off)"})
    uf = UF()
    out = {}
    for kind, label in (("proved", "distinct open questions: machines proved to halt together count once"),
                        ("conditional", "for planning: ties proved under one open condition also merged"),
                        ("observed", "if every observed coupling held (nothing proved)")):
        before = len(open_) - sum(len(g) - 1 for g in uf.groups())
        used = []
        extra = [r["machines"] for r in rels if r["kind"] == kind]
        if kind == "observed":
            extra += [[e["a"], e["b"]] for e in layers["same_run"]] + [[e["a"], e["b"]] for e in layers["slowed"]]
        for ms in extra:
            ms = [m for m in ms if m in open_]
            for a, b in zip(ms, ms[1:]):
                if uf.find(a) != uf.find(b):
                    used.append([a, b])
                uf.union(a, b)
        n = len(open_) - sum(len(g) - 1 for g in uf.groups())
        steps.append({"key": kind, "n": n, "minus": before - n, "label": label})
        out[kind] = uf.groups()
    return steps, out, dec


def recent_changes():
    import build_overview
    _, entries = build_overview.recent_entries()
    keep = [e for e in entries if e.get("kind") in ("nonhalting", "halts", "equivalence")]
    return [{"date": e["date"], "kind": e["kind"], "title": e["title"], "machines": e.get("machines", [])}
            for e in keep[:8]]


def nice_date(d):
    import build_overview
    y, m, dd = d.split("-")
    return f"{int(dd)} {build_overview.MONTHS[int(m) - 1]} {y}"


def build():
    rows = index_rows()
    rels = load_relations()
    layers = related_layers()
    steps, groups, dec = count(rows, rels, layers)
    by = {r["m"]: r for r in rows}
    names = set()
    for r in rels:
        names.update(r["machines"])
    for es in layers.values():
        for e in es:
            names.update((e["a"], e["b"]))
    recent = recent_changes()
    for e in recent:
        names.update(m for m in e["machines"] if m in by)
    nodes = []
    for m in sorted(names):
        r = by.get(m)
        if r is None:
            continue
        nodes.append({"m": m, "dec": r["dec"], "st": r["st"], "fm": r["fm"], "g": r["g"], "x": r["x"], "p": r["p"]})
    data = {"nodes": nodes, "rels": rels, "layers": layers, "steps": steps, "groups": groups, "recent": recent,
            "repo": REPO_URL}
    js = json.dumps(data, separators=(",", ":"), ensure_ascii=False).replace("</", "<\\/")
    os.makedirs(bp.PAGES, exist_ok=True)
    with open(OUT, "w") as f:
        f.write(PAGE.replace("__DATA__", js).replace("__ASOF__", nice_date(recent[0]["date"]) if recent else ""))
    return OUT


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Equivalence map of the BB(6) holdouts</title>
<meta name="description" content="Which BB(6) holdouts share one halting question: twins, start twins, conditional pairs and their conditions, and how many distinct questions are left.">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Atkinson+Hyperlegible:ital,wght@0,400;0,700;1,400&family=Martian+Mono:wght@400;500;700&display=swap">
<style>
:root{--paper:#EEF1F5;--surface:#FFFFFF;--sunk:#E3E8EF;--ink:#142033;--muted:#5A6679;--rule:#D0D8E2;--link:#2B59CF;
 --never:#1C7A4D;--halts:#B4541A;--open:#FFFFFF;--openline:#142033;
 --proved:#1C7A4D;--cond:#2B59CF;--parted:#B3363A;--obs:#7A869A;--rel:#A9B3C1;
 --mono:"Martian Mono",ui-monospace,Menlo,Consolas,monospace;--body:"Atkinson Hyperlegible",system-ui,sans-serif;color-scheme:light}
@media (prefers-color-scheme: dark){:root{--paper:#0E131A;--surface:#161E29;--sunk:#0B1016;--ink:#E5EBF3;--muted:#95A2B4;--rule:#2B3644;--link:#7C9DFF;
 --never:#5CC893;--halts:#F0935C;--open:#161E29;--openline:#E5EBF3;--proved:#5CC893;--cond:#7C9DFF;--parted:#F08488;--obs:#8995A8;--rel:#4A5566;color-scheme:dark}}
*{box-sizing:border-box}
body{margin:0;background:var(--paper);color:var(--ink);font:16px/1.55 var(--body)}
.wrap{max-width:1400px;margin:0 auto;padding:28px 16px 64px;display:grid;gap:20px}
h1,h2,h3{font-family:var(--mono);margin:0;letter-spacing:-.01em}
h1{font-size:clamp(1.3rem,3vw,1.9rem)} h2{font-size:.82rem;text-transform:uppercase;letter-spacing:.08em;color:var(--muted)}
h3{font-size:.95rem}
p{margin:0;max-width:78ch} a{color:var(--link)}
code,.mono{font-family:var(--mono);font-size:.8em;overflow-wrap:anywhere}
.crumb{font-size:.9rem;color:var(--muted)}
.panel{background:var(--surface);border:1px solid var(--rule);border-radius:8px;padding:16px;display:grid;gap:12px;min-width:0}
.big{display:flex;flex-wrap:wrap;gap:6px 28px;align-items:baseline}
.big b{font:700 2.6rem/1 var(--mono)} .big span{color:var(--muted)}
.fall{display:grid;gap:6px}
.fall button{all:unset;cursor:pointer;display:grid;grid-template-columns:minmax(0,1fr) 5.5ch;gap:10px;align-items:center;padding:3px 4px;border-radius:6px}
.fall button:hover,.fall button[aria-pressed=true]{background:var(--sunk)}
.fall button:focus-visible{outline:2px solid var(--link)}
.track{position:relative;height:30px;background:var(--sunk);border-radius:4px;overflow:hidden}
.track i{position:absolute;top:0;bottom:0;left:0;border-radius:4px}
.track em{position:absolute;top:0;bottom:0;background:repeating-linear-gradient(135deg,transparent 0 4px,var(--rule) 4px 7px)}
.track small{position:absolute;left:8px;top:5px;font-size:.84rem;color:var(--ink);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:calc(100% - 16px)}
.fall b{font:700 1rem var(--mono);text-align:right}
.main{display:grid;grid-template-columns:minmax(0,1fr) 380px;gap:16px;align-items:start}
@media (max-width:960px){.main{grid-template-columns:1fr}}
.controls{display:flex;flex-wrap:wrap;gap:6px 14px;align-items:center;font-size:.88rem}
.controls label{display:inline-flex;gap:6px;align-items:center;cursor:pointer}
input[type=search]{flex:1 1 260px;min-width:0;padding:7px 10px;border:1px solid var(--rule);border-radius:6px;background:var(--paper);color:var(--ink);font:13px var(--mono)}
.sw{display:inline-block;width:26px;height:0;border-top:3px solid;vertical-align:middle}
.dot{display:inline-block;width:11px;height:11px;border-radius:50%;vertical-align:-1px;border:1.5px solid var(--openline)}
#graph{width:100%;height:640px;display:block;background:var(--paper);border-radius:6px;border:1px solid var(--rule);touch-action:none;cursor:grab}
#graph text{font:10px var(--mono);fill:var(--muted);pointer-events:none}
#graph text.cl{font:600 11px var(--body);fill:var(--ink)}
#graph .n{cursor:pointer}
#graph .n.sel circle{stroke-width:3;stroke:var(--link)}
#graph .dim{opacity:.13}
#side{position:sticky;top:12px;max-height:calc(100vh - 24px);overflow:auto}
#side dl{display:grid;grid-template-columns:auto 1fr;gap:4px 10px;margin:0;font-size:.9rem} #side dt{color:var(--muted)} #side dd{margin:0}
.rel{border-left:4px solid var(--rule);padding:6px 10px;background:var(--paper);border-radius:4px;display:grid;gap:4px;font-size:.88rem}
.rel.k-proved{border-color:var(--proved)} .rel.k-oneway{border-color:var(--proved)} .rel.k-conditional{border-color:var(--cond)}
.rel.k-parted{border-color:var(--parted)} .rel.k-observed{border-color:var(--obs)}
.tag{font:600 .7rem var(--mono);padding:1px 6px;border-radius:4px;background:var(--sunk);white-space:nowrap}
.cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(330px,1fr));gap:12px}
.card{background:var(--surface);border:1px solid var(--rule);border-radius:8px;padding:12px;display:grid;gap:8px;align-content:start}
.card ul{margin:0;padding-left:0;list-style:none;display:grid;gap:3px}
.card li{display:grid;grid-template-columns:auto 1fr;gap:6px;align-items:baseline}
.card .cond{font-size:.85rem;color:var(--muted)}
.card button,.linkbtn{all:unset;cursor:pointer;color:var(--link);font-size:.85rem;text-decoration:underline}
.recent{display:grid;gap:6px;font-size:.9rem} .recent div{display:grid;grid-template-columns:7.5em auto 1fr;gap:10px;align-items:baseline}
#tip{position:fixed;pointer-events:none;background:var(--surface);border:1px solid var(--rule);border-radius:6px;padding:6px 8px;font:12px var(--mono);display:none;max-width:min(90vw,520px);z-index:5}
footer{font-size:.88rem;color:var(--muted)}
.hint{font-size:.85rem;color:var(--muted)}
</style>
</head>
<body>
<main class="wrap">
<header style="display:grid;gap:10px">
 <p class="crumb"><a href="../index.html">Busy Beaver Explorer</a> / <a href="index.html">holdouts</a> / equivalence map</p>
 <h1>How many questions are really left?</h1>
 <p>Some holdouts are not separate questions: a proof ties their halting together, so settling one settles the others.
 Others are tied only if one more fact holds, and some looked tied but turned out to part. This page draws all of
 these ties from <a href="__REPO__holdouts/EQUIVALENCES.md">EQUIVALENCES.md</a> and counts what is left, using the current
 decision of every holdout (as of __ASOF__).</p>
</header>

<section class="panel" aria-labelledby="h-count">
 <h2 id="h-count">The count</h2>
 <div class="big" id="big"></div>
 <div class="fall" id="fall" role="group" aria-label="Count, step by step. Pick a step to see its ties on the graph."></div>
 <p class="hint">Pick a step to show only the ties it uses. Striped part: what that step takes off.</p>
</section>

<section class="main">
 <div class="panel">
  <h2>The map</h2>
  <div class="controls" id="layers"></div>
  <div class="controls">
   <input type="search" id="q" placeholder="Find a machine (any part of its name)" aria-label="Find a machine">
   <button class="linkbtn" id="reset" type="button">reset view</button>
  </div>
  <svg id="graph" role="img" aria-label="Graph of machines (dots) and the ties between them (lines)"></svg>
  <div class="controls" style="color:var(--muted)">
   <span><span class="dot" style="background:var(--open)"></span>open</span>
   <span><span class="dot" style="background:var(--never);border-color:var(--never)"></span>never halts</span>
   <span><span class="dot" style="background:var(--halts);border-color:var(--halts)"></span>halts</span>
   <span><span class="sw" style="border-color:var(--proved)"></span> proved to halt together</span>
   <span><span class="sw" style="border-color:var(--cond);border-top-style:dashed"></span> proved, given a condition</span>
   <span><span class="sw" style="border-color:var(--parted);border-top-style:dotted"></span> tie fails or cannot come from the tables</span>
   <span><span class="sw" style="border-color:var(--obs);border-top-width:1px"></span> observed only</span>
  </div>
  <p class="hint">Drag to pan, scroll or pinch to zoom, click a dot or a line for details.</p>
 </div>
 <aside class="panel" id="side" aria-live="polite"></aside>
</section>

<section class="panel" aria-labelledby="h-classes">
 <h2 id="h-classes">The tied groups and their conditions</h2>
 <p>Each card is one group of open machines that counts as one question, proved outright (green) or given its
 condition (blue). The condition is the one open fact the tie still needs; in every case it is also a fact any
 non-halting proof of these machines would have to establish.</p>
 <div class="cards" id="cards"></div>
</section>

<section class="panel" aria-labelledby="h-parted">
 <h2 id="h-parted">Ties that were tried and failed</h2>
 <div class="cards" id="parted"></div>
</section>

<section class="panel" aria-labelledby="h-recent">
 <h2 id="h-recent">Latest changes to the count</h2>
 <div class="recent" id="recent"></div>
</section>

<footer>Built by <code>holdouts/equiv_map.py</code> from <code>holdouts/equivalences.json</code>, <code>holdouts/related.json</code> and
every holdout's <code>status.json</code>. The text of each tie is in <a href="__REPO__holdouts/EQUIVALENCES.md">EQUIVALENCES.md</a>.</footer>
</main>
<div id="tip"></div>
<script>
const D = __DATA__;
const $ = s => document.querySelector(s);
const NS = "http://www.w3.org/2000/svg";
const KIND = {proved: "proved to halt together", oneway: "one implies the other", conditional: "proved, given a condition",
  parted: "tie fails", observed: "observed only", same_run: "same run (10^7 steps)", slowed: "slowed copy",
  same_tapes: "same tapes seen", same_table: "same table, other start"};
const LAYERS = [["proved", 1], ["oneway", 1], ["conditional", 1], ["parted", 1], ["observed", 1],
  ["same_run", 0], ["slowed", 0], ["same_tapes", 0], ["same_table", 0]];
const DEC = {open: "open", nonhalting: "never halts", halts: "halts"};
const ST = {here: "decided here (Lean)", outside: "decided by an outside proof compiled here", computed: "decided by a trusted computation",
  open: "open", cryptid: "open (hard cryptid)", merged: "decided upstream", pr: "open upstream pull request"};
const esc = s => String(s).replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));
const node = {}; D.nodes.forEach((n, i) => { n.i = i; node[n.m] = n; });
// every edge: relations first, then related.json layers
const E = [];
D.rels.forEach((r, ri) => { const ms = r.machines.filter(m => node[m]);
  if (r.kind === "oneway") E.push({a: ms[0], b: ms[1], k: r.kind, r: ri});
  else if (ms.length > 2 && r.label.startsWith("T63")) ms.slice(1).forEach(m => E.push({a: ms[0], b: m, k: r.kind, r: ri}));
  else for (let i = 1; i < ms.length; i++) E.push({a: ms[i - 1], b: ms[i], k: r.kind, r: ri}); });
for (const [k, es] of Object.entries(D.layers)) es.forEach(e => { if (node[e.a] && node[e.b]) E.push({a: e.a, b: e.b, k, note: e.note}); });
const on = Object.fromEntries(LAYERS); let focus = null; let sel = null; let stepSel = null;

// ---------------------------------------------------------------- the count
const steps = D.steps, max = steps[0].n;
const tied = steps.find(s => s.key === "proved").n, plan = steps.find(s => s.key === "conditional").n;
$("#big").innerHTML = `<div><b>${tied}</b> <span>distinct open questions</span></div>` +
  `<div><b>${plan}</b> <span>for planning, if the proved conditions hold</span></div>` +
  `<div><b>${steps[1].n}</b> <span>open machines of ${max}</span></div>`;
const SCOL = {all: "var(--rel)", decided: "var(--obs)", proved: "var(--proved)", conditional: "var(--cond)", observed: "var(--rel)"};
steps.forEach((s, i) => {
  const b = document.createElement("button"); b.type = "button"; b.setAttribute("aria-pressed", "false");
  const w = 100 * s.n / max, cut = 100 * (s.minus || 0) / max;
  b.innerHTML = `<div class="track"><i style="width:${w}%;background:${SCOL[s.key]};opacity:.35"></i>` +
    (cut ? `<em style="left:${w}%;width:${cut}%"></em>` : "") + `<small>${esc(s.label)}${s.minus ? ` (−${s.minus})` : ""}</small></div><b>${s.n}</b>`;
  b.onclick = () => { stepSel = stepSel === s.key ? null : s.key;
    document.querySelectorAll("#fall button").forEach(x => x.setAttribute("aria-pressed", x === b && stepSel ? "true" : "false"));
    showStep(); };
  $("#fall").append(b);
});
function showStep() {
  if (!stepSel || stepSel === "all") { focus = null; draw(); return; }
  if (stepSel === "decided") { focus = new Set(D.nodes.filter(n => n.dec !== "open").map(n => n.m)); draw(); return; }
  const ks = {proved: ["proved"], conditional: ["proved", "conditional"], observed: ["proved", "conditional", "observed", "same_run", "slowed"]}[stepSel];
  ks.forEach(k => { if (!on[k]) { on[k] = 1; const c = document.getElementById("L-" + k); if (c) c.checked = true; } });
  focus = new Set(); E.filter(e => ks.includes(e.k)).forEach(e => { focus.add(e.a); focus.add(e.b); });
  layout(); draw();
}

// ---------------------------------------------------------------- layer toggles
LAYERS.forEach(([k]) => {
  const n = E.filter(e => e.k === k).length; if (!n) return;
  const l = document.createElement("label");
  l.innerHTML = `<input type="checkbox" id="L-${k}" ${on[k] ? "checked" : ""}> ${KIND[k]} <span style="color:var(--muted)">(${n})</span>`;
  l.querySelector("input").onchange = ev => { on[k] = ev.target.checked ? 1 : 0; layout(); draw(); };
  $("#layers").append(l);
});

// ---------------------------------------------------------------- layout (force, deterministic)
const svg = $("#graph"); let W = 1000, H = 640; let view = {x: 0, y: 0, s: 1};
const P = D.nodes.map((n, i) => ({x: Math.cos(i * 2.39996) * 18 * Math.sqrt(i + 1), y: Math.sin(i * 2.39996) * 18 * Math.sqrt(i + 1), vx: 0, vy: 0}));
function live() { const es = E.filter(e => on[e.k] || (sel && (e.a === sel || e.b === sel))); const vs = new Set(); es.forEach(e => { vs.add(e.a); vs.add(e.b); });
  if (sel && node[sel]) vs.add(sel); return {es, vs: [...vs].map(m => node[m].i)}; }
function layout() {
  const {es, vs} = live(); const idx = new Set(vs);
  const adj = es.map(e => [node[e.a].i, node[e.b].i, e.k]);
  const L = {proved: 34, oneway: 34, conditional: 40, parted: 60, observed: 55, same_run: 50, slowed: 50, same_tapes: 70, same_table: 80};
  for (let it = 0; it < 420; it++) {
    const t = 1 - it / 420;
    for (const i of vs) { const p = P[i]; p.vx *= .5; p.vy *= .5; p.vx -= p.x * .012; p.vy -= p.y * .012; }
    for (let a = 0; a < vs.length; a++) for (let b = a + 1; b < vs.length; b++) {
      const p = P[vs[a]], q = P[vs[b]]; let dx = p.x - q.x, dy = p.y - q.y, d2 = dx * dx + dy * dy + .01;
      if (d2 > 90000) continue; const f = 900 / d2; p.vx += dx * f * .05; p.vy += dy * f * .05; q.vx -= dx * f * .05; q.vy -= dy * f * .05; }
    for (const [i, j, k] of adj) { const p = P[i], q = P[j]; const dx = q.x - p.x, dy = q.y - p.y, d = Math.hypot(dx, dy) + .01;
      const f = (d - L[k]) / d * .12; p.vx += dx * f; p.vy += dy * f; q.vx -= dx * f; q.vy -= dy * f; }
    for (const i of vs) { const p = P[i]; p.x += p.vx * t; p.y += p.vy * t; }
  }
  fit(vs);
}
function fit(vs) { if (!vs.length) return; let x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9;
  vs.forEach(i => { x0 = Math.min(x0, P[i].x); x1 = Math.max(x1, P[i].x); y0 = Math.min(y0, P[i].y); y1 = Math.max(y1, P[i].y); });
  const r = svg.getBoundingClientRect(); W = r.width || 1000; H = r.height || 640;
  const s = Math.min(W / (x1 - x0 + 80), H / (y1 - y0 + 80), 3);
  view = {s, x: W / 2 - s * (x0 + x1) / 2, y: H / 2 - s * (y0 + y1) / 2}; }

// ---------------------------------------------------------------- drawing
const COL = {proved: "var(--proved)", oneway: "var(--proved)", conditional: "var(--cond)", parted: "var(--parted)", observed: "var(--obs)",
  same_run: "var(--obs)", slowed: "var(--obs)", same_tapes: "var(--rel)", same_table: "var(--rel)"};
const DASH = {conditional: "6 4", parted: "2 4", same_run: "4 3", slowed: "4 3", same_tapes: "1 3", same_table: "1 3"};
const WID = {proved: 3.5, oneway: 2.5, conditional: 2.5, parted: 2.5, observed: 1.3, same_run: 1.3, slowed: 1.3, same_tapes: 1, same_table: 1};
const FILL = {open: "var(--open)", nonhalting: "var(--never)", halts: "var(--halts)"};
const newest = new Set(D.recent.filter(r => r.kind !== "equivalence").slice(0, 3).flatMap(r => r.machines));
function el(t, a, p) { const e = document.createElementNS(NS, t); for (const k in a) e.setAttribute(k, a[k]); if (p) p.append(e); return e; }
function draw() {
  svg.innerHTML = ""; const {es, vs} = live(); const g = el("g", {transform: `translate(${view.x},${view.y}) scale(${view.s})`}, svg);
  el("defs", {}, svg).innerHTML = `<marker id="arr" viewBox="0 0 10 10" refX="16" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="var(--proved)"/></marker>`;
  const q = $("#q").value.trim().toUpperCase();
  const hit = m => q && m.toUpperCase().includes(q);
  const dimN = m => (focus && !focus.has(m)) || (q && !hit(m));
  for (const e of es) { const p = P[node[e.a].i], r = P[node[e.b].i];
    const ln = el("line", {x1: p.x, y1: p.y, x2: r.x, y2: r.y, stroke: COL[e.k], "stroke-width": WID[e.k] / Math.sqrt(view.s), "stroke-linecap": "round"}, g);
    if (DASH[e.k]) ln.setAttribute("stroke-dasharray", DASH[e.k]);
    if (e.k === "oneway") ln.setAttribute("marker-end", "url(#arr)");
    if (dimN(e.a) && dimN(e.b)) ln.classList.add("dim");
    const hitl = el("line", {x1: p.x, y1: p.y, x2: r.x, y2: r.y, stroke: "transparent", "stroke-width": 10 / view.s, style: "cursor:pointer"}, g);
    hitl.onclick = ev => { ev.stopPropagation(); showEdge(e); };
    hitl.onmousemove = ev => tip(ev, `${KIND[e.k]}${e.r !== undefined ? " · " + D.rels[e.r].label : ""}`); hitl.onmouseleave = untip;
  }
  // one label per connected group of ties, at its top
  const done = new Set();
  es.forEach(e => { if (e.r === undefined || done.has(e.a)) return; const cs = compSet(e.a, es); cs.forEach(m => done.add(m));
    const labs = [...new Set(es.filter(x => x.r !== undefined && cs.has(x.a)).map(x => D.rels[x.r].label))];
    let y = 1e9, x0 = 1e9, x1 = -1e9; cs.forEach(m => { const p = P[node[m].i]; y = Math.min(y, p.y); x0 = Math.min(x0, p.x); x1 = Math.max(x1, p.x); });
    const t = el("text", {x: (x0 + x1) / 2, y: y - 12 / view.s, "text-anchor": "middle", class: "cl", style: `font-size:${11 / view.s}px`}, g);
    t.textContent = labs.join(" + "); if ([...cs].every(dimN)) t.classList.add("dim"); });
  for (const i of vs) { const n = D.nodes[i], p = P[i];
    const gg = el("g", {class: "n" + (sel === n.m ? " sel" : ""), transform: `translate(${p.x},${p.y})`}, g);
    const rr = 6.5 / Math.sqrt(view.s);
    if (newest.has(n.m)) el("circle", {r: rr + 4 / view.s, fill: "none", stroke: "var(--never)", "stroke-width": 1.5 / view.s, "stroke-dasharray": `${3 / view.s} ${2 / view.s}`}, gg);
    el("circle", {r: rr, fill: FILL[n.dec], stroke: n.dec === "open" ? "var(--openline)" : FILL[n.dec], "stroke-width": 1.5 / view.s}, gg);
    if (dimN(n.m)) gg.classList.add("dim");
    if (hit(n.m) || sel === n.m) { const t = el("text", {x: 0, y: rr + 12 / view.s, "text-anchor": "middle", style: `font-size:${10 / view.s}px`}, gg); t.textContent = n.m; }
    gg.onclick = ev => { ev.stopPropagation(); showNode(n.m); };
    gg.onmousemove = ev => tip(ev, `${n.m}<br>${DEC[n.dec]}${n.fm ? " · " + n.fm : ""}`); gg.onmouseleave = untip;
  }
}
function compSet(m, es) { const s = new Set([m]); let grow = true;
  while (grow) { grow = false; for (const e of es) { if (e.r === undefined) continue;
    if (s.has(e.a) !== s.has(e.b)) { s.add(e.a); s.add(e.b); grow = true; } } } return s; }
function comp(m, es) { return [...compSet(m, es)].sort()[0]; }
const tipE = $("#tip");
function tip(ev, h) { tipE.innerHTML = h; tipE.style.display = "block"; tipE.style.left = Math.min(ev.clientX + 12, innerWidth - 300) + "px"; tipE.style.top = ev.clientY + 12 + "px"; }
function untip() { tipE.style.display = "none"; }

// ---------------------------------------------------------------- pan and zoom
let drag = null;
svg.addEventListener("pointerdown", e => { drag = {x: e.clientX, y: e.clientY, vx: view.x, vy: view.y, moved: false}; svg.setPointerCapture(e.pointerId); });
svg.addEventListener("pointermove", e => { if (!drag) return; const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
  if (Math.abs(dx) + Math.abs(dy) > 3) drag.moved = true; if (drag.moved) { view.x = drag.vx + dx; view.y = drag.vy + dy; draw(); } });
svg.addEventListener("pointerup", e => { const m = drag && drag.moved; drag = null; if (!m && e.target === svg) { sel = null; showIntro(); draw(); } });
svg.addEventListener("wheel", e => { e.preventDefault(); const r = svg.getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top;
  const f = Math.exp(-e.deltaY * .0015); view.x = mx - (mx - view.x) * f; view.y = my - (my - view.y) * f; view.s *= f; draw(); }, {passive: false});
$("#q").oninput = () => { const q = $("#q").value.trim().toUpperCase(); const ms = D.nodes.filter(n => q && n.m.toUpperCase().includes(q));
  if (ms.length === 1) { sel = ms[0].m; showNode(sel, true); } else draw(); };
$("#reset").onclick = () => { focus = null; stepSel = null; sel = null; $("#q").value = ""; document.querySelectorAll("#fall button").forEach(x => x.setAttribute("aria-pressed", "false")); layout(); draw(); showIntro(); };

// ---------------------------------------------------------------- side panel
const link = (href, t) => `<a href="${esc(href)}">${t}</a>`;
function relHtml(r) {
  return `<div class="rel k-${r.kind}"><div><span class="tag">${KIND[r.kind]}</span> <b>${esc(r.label)}</b></div>` +
    `<div>${r.machines.map(m => `<code>${esc(m)}</code>`).join(r.kind === "oneway" ? " ⇒ " : " · ")}</div>` +
    `<div>${esc(r.how)}</div>` + (r.condition ? `<div><b>Condition:</b> ${esc(r.condition)}</div>` : "") +
    `<div class="hint">Rests on: ${esc(r.rests)} · ${esc(r.date)} · ${link(D.repo + r.src, "source")}</div></div>`;
}
function showNode(m, centre) {
  sel = m; const n = node[m];
  if (!E.some(e => on[e.k] && (e.a === m || e.b === m))) layout();
  if (centre) { const p = P[n.i]; view.x = W / 2 - view.s * p.x; view.y = H / 2 - view.s * p.y; }
  const rs = D.rels.filter(r => r.machines.includes(m));
  const ls = E.filter(e => e.r === undefined && (e.a === m || e.b === m));
  $("#side").innerHTML = `<h3 class="mono" style="font-size:.85rem">${esc(m)}</h3><dl><dt>status</dt><dd>${DEC[n.dec]} — ${ST[n.st] || n.st}</dd>` +
    (n.fm ? `<dt>family</dt><dd>${esc(n.fm)}</dd>` : "") + `<dt>pages</dt><dd>${link(n.x, "explainer")} · ${link(n.p, "proof status")}</dd></dl>` +
    (rs.length ? `<h2>Ties</h2>` + rs.map(relHtml).join("") : "") +
    (ls.length ? `<h2>Evidence links</h2>` + ls.map(e => { const o = e.a === m ? e.b : e.a;
      return `<div class="rel"><div><span class="tag">${KIND[e.k]}</span></div><div><button class="linkbtn" data-m="${esc(o)}">${esc(o)}</button></div><div class="hint">${esc(e.note)}${e.k === "same_table" && node[o].dec !== n.dec ? `. ${o === m ? "" : "Its decision does not carry over: the other start is " + DEC[node[o].dec] + "."}` : ""}</div></div>`; }).join("") : "");
  $("#side").querySelectorAll("[data-m]").forEach(b => b.onclick = () => showNode(b.dataset.m, true));
  draw();
}
function showEdge(e) {
  if (e.r !== undefined) { $("#side").innerHTML = relHtml(D.rels[e.r]); return; }
  $("#side").innerHTML = `<div class="rel"><div><span class="tag">${KIND[e.k]}</span></div><div><code>${esc(e.a)}</code> · <code>${esc(e.b)}</code></div><div class="hint">${esc(e.note)}</div>` +
    `<div class="hint">Evidence from <code>related.json</code> (runs of 10^7 steps); nothing about halting together is proved.</div></div>`;
}
function showIntro() {
  $("#side").innerHTML = `<h2>Reading the map</h2><p>Each dot is a holdout and each line a tie between two of them. Green lines are
  proofs that two machines halt together, with no condition. Blue dashed lines are proofs that need one more open fact,
  shown on each card below. Red dotted lines are ties that were tried and fail, or that no argument from the tables can give.
  Grey lines are couplings seen in runs and nothing more.</p><p>A ring marks the newest decisions.</p>
  <p class="hint">Pick a dot or a line to read the proof, its condition and where it is in the repository.</p>`;
}

// ---------------------------------------------------------------- cards
function card(title, kind, ms, rels) {
  const conds = [...new Set(rels.map(r => r.condition).filter(Boolean))];
  const c = document.createElement("div"); c.className = "card";
  c.innerHTML = `<div><span class="tag" style="color:${COL[kind]}">${KIND[kind]}</span></div><h3>${esc(title)}</h3>` +
    `<div class="hint">${ms.length} machines${ms.every(m => node[m].dec !== "open") ? ", all decided now, so the tie no longer changes the count" : kind === "parted" || kind === "oneway" ? "" : ", one question"}</div>` +
    `<ul>${ms.map(m => `<li><span class="dot" style="background:${FILL[node[m].dec]};${node[m].dec === "open" ? "" : "border-color:" + FILL[node[m].dec]}"></span><button data-m="${esc(m)}" class="mono" style="font-size:.72rem">${esc(m)}</button></li>`).join("")}</ul>` +
    (conds.length ? `<div class="cond"><b>Condition${conds.length > 1 ? "s" : ""}:</b> ${conds.slice(0, 3).map(esc).join(" · ")}${conds.length > 3 ? ` · and ${conds.length - 3} more of the same kind` : ""}</div>` : `<div class="cond">${esc(rels[0].how)}</div>`) +
    `<div class="hint">Rests on: ${[...new Set(rels.map(r => r.rests))].map(esc).join("; ")}</div>`;
  c.querySelectorAll("[data-m]").forEach(b => b.onclick = () => { showNode(b.dataset.m, true); svg.scrollIntoView({behavior: "smooth", block: "center"}); });
  return c;
}
function groupsOf(kinds) {
  const uf = {}; const f = x => { while (uf[x] && uf[x] !== x) x = uf[x]; return x; };
  D.rels.filter(r => kinds.includes(r.kind)).forEach(r => r.machines.forEach(m => { uf[m] = uf[m] || m; uf[f(m)] = f(r.machines[0]); }));
  const g = {}; Object.keys(uf).forEach(m => (g[f(m)] = g[f(m)] || []).push(m)); return Object.values(g);
}
groupsOf(["proved", "conditional"]).map(ms => { const rels = D.rels.filter(r => TIES(r) && r.machines.some(m => ms.includes(m)));
  const kind = rels.every(r => r.kind === "proved") ? "proved" : "conditional";
  const title = [...new Set(rels.map(r => r.label))].join(" + ");
  return {ms: ms.sort(), rels, kind, title}; })
  .sort((a, b) => (a.kind === "proved" ? 0 : 1) - (b.kind === "proved" ? 0 : 1) || b.ms.length - a.ms.length)
  .forEach(x => $("#cards").append(card(x.title, x.kind, x.ms, x.rels)));
function TIES(r) { return r.kind === "proved" || r.kind === "conditional"; }
D.rels.filter(r => r.kind === "parted" || r.kind === "oneway").forEach(r => $("#parted").append(card(r.label, r.kind, r.machines, [r])));

// ---------------------------------------------------------------- recent
D.recent.forEach(r => { const d = document.createElement("div");
  const eff = r.kind === "equivalence" ? "one question fewer" : r.kind === "halts" ? "decided: halts" : "decided: never halts";
  d.innerHTML = `<span class="mono">${esc(r.date)}</span><span class="tag">${eff}</span><span>${esc(r.title)} ` +
    r.machines.filter(m => node[m]).map(m => `<button class="linkbtn" data-m="${esc(m)}">map</button>`).slice(0, 1).join("") + `</span>`;
  d.querySelectorAll("[data-m]").forEach(b => b.onclick = () => { const k = E.find(e => e.a === b.dataset.m || e.b === b.dataset.m); showNode(b.dataset.m, true); svg.scrollIntoView({behavior: "smooth", block: "center"}); });
  $("#recent").append(d); });

addEventListener("resize", () => { layout(); draw(); });
layout(); draw(); showIntro();
</script>
</body>
</html>
""".replace("__REPO__", REPO_URL)


if __name__ == "__main__":
    print(build())
