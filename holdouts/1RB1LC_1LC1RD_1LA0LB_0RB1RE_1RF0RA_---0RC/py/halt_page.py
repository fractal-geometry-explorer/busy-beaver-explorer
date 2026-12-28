"""Write pages/holdouts/<machine>/halt.html: the A(a, b) orbit of the halting holdout, visit by visit, to the halt.

usage: python3 holdouts/1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC/py/halt_page.py

Reads c/abfast_log.txt (every near visit 1 <= b - a <= 8 and every reset of the orbit from A(2, 9)) and
c/abseg_log.txt (the 80 checkpoints with exact step counts) and c/coq_checkpoints.txt (the 401 checkpoints of the Coq
proof), checks the rules below against both logs for the first
3.5 million visits, and embeds the logs (about 9 KB) in one self-contained page. The page runs the rules in the
browser with BigInt, checks them against the Turing machine itself for the first visits, and can jump to any
logged visit, the halting one included.
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MD = os.path.dirname(HERE)
M = os.path.basename(MD)
REPO = os.path.dirname(os.path.dirname(MD))
sys.path.insert(0, os.path.join(REPO, "tools", "pages"))
import hand_style  # noqa: E402

OUT = os.path.join(REPO, "pages", "holdouts", M, "halt.html")


def op(a, b):
    """One visit of the rules (README, "The recursion in rule form"): (next visit or None, steps, kind)."""
    if b == 3 and a >= 2:
        return None, 11, "halt"
    if b == 2 and a >= 4:
        return (a - 3, 7), 25, "b2"
    if a >= b >= 4:
        return (a - b + 1, 2 * b + 3), 2 * b * b + b + 5, "swap"
    d = b - a
    if a % 2 == 0 and d >= 3:
        return (2 * a + 4, b - a - 1), 2 * a * a + 12 * a - 1, "grow"
    if a % 2 == 1 and d >= 4:
        return (2 * a + 3, b - a), 2 * a * a + 12 * a + 13, "grow"
    if a % 2 == 1 and d == 3:
        return (2 * a + 1, 9), 2 * a * a + 12 * a + 39, "p3"
    if d == 2:
        return (1, 2 * a + 7), 2 * a * a + 9 * a + 23, "p2"
    if d == 1:
        return (4, 2 * a + 4), 2 * a * a + 5 * a + 7, "p1"
    raise ValueError((a, b))


def read_logs():
    near, resets = [], []
    for line in open(os.path.join(MD, "c", "abfast_log.txt")):
        f = dict(x.split("=") for x in line.split()[1:] if "=" in x)
        if line.startswith("near"):
            near.append([int(f["i"]), int(f["g"]), str(f["a"]), str(f["b"])])
        elif line.startswith("reset"):
            kind = line.split()[2]
            resets.append([int(f["i"]), kind, str(f["a"]), str(f["b"])])
    cps, total = [[0, "2", "9", "52"]], 52
    for line in open(os.path.join(MD, "c", "abseg_log.txt")):
        if not line.startswith("seg"):
            continue
        f = dict(x.split("=") for x in line.split()[1:] if "=" in x)
        total += int(f["dT"])
        if "HALT" in line:  # the last segment ends at the halt: A(a, 3), then 11 halting steps (included in dT)
            cps.append([int(f["h"]), f["a"], "3", str(total)])
        else:
            cps.append([int(f["i1"]), f["a1"], f["b1"], str(total)])
    return near, resets, cps


def check(near, resets, cps, visits=3_500_000):
    """The rules reproduce the logs over the first `visits` visits, and the last logged near visit halts."""
    a, b = 2, 9
    got_n, got_r = [], []
    for i in range(visits):
        if 1 <= b - a <= 8:
            got_n.append([i, b - a, str(a), str(b)])
        nxt, _, kind = op(a, b)
        if kind in ("p3", "p2", "p1", "b2"):
            got_r.append([i, kind, str(nxt[0]), str(nxt[1])])
        a, b = nxt
    assert got_n == [x for x in near if x[0] < visits], "near visits differ"
    assert got_r == [x for x in resets if x[0] < visits], "resets differ"
    i, g, a, b = near[-1]
    nxt, _, _ = op(int(a), int(b))
    assert op(*nxt)[2] == "halt" and g == 4 and int(a) % 2 == 0
    assert cps[-1][3] == "346613804468191894895080818748230768977389", cps[-1]
    return len(got_n), len(got_r)


def read_coq(cps):
    """The 401 checkpoints of the Coq proof (c/coq_checkpoints.txt), compared with the C checkpoints they share."""
    with open(os.path.join(MD, "c", "coq_checkpoints.txt")) as f:
        rows = [line.split() for line in f if not line.startswith("#")]
    assert len(rows) == 401 and rows[0] == ["0", "2", "9"]
    assert [int(r[0]) for r in rows[:400]] == [2 * 10**11 * i for i in range(400)]
    at = {int(v): (a, b) for v, a, b in rows}
    assert all(at[int(c[0])] == (c[1], c[2]) for c in cps), "Coq and C checkpoints differ"
    return [[a, b] for _, a, b in rows]


EXTRA_CSS = r"""
.bar{position:relative;height:34px;border-radius:8px;background:var(--sunk);overflow:hidden;margin:10px 0 4px}
.bar .fa{position:absolute;left:0;top:0;bottom:0;background:var(--accent)}
.bar .mid{position:absolute;top:-2px;bottom:-2px;width:2px;background:var(--open);left:50%}
.bar .lab{position:absolute;top:7px;font:600 .8rem var(--mono);color:var(--fg)}
.scale{display:flex;justify-content:space-between;font-size:.78rem;color:var(--muted)}
.readout{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:10px;margin-top:12px}
.readout div{background:var(--bg);border:1px solid var(--line);border-radius:8px;padding:8px 10px;font-size:.88rem}
.readout b{display:block;font:600 .72rem var(--body);letter-spacing:.06em;text-transform:uppercase;color:var(--muted)}
.readout .v{font-family:var(--mono);overflow-wrap:anywhere}
.rule{font-family:var(--mono);font-size:.86rem;background:var(--sunk);border-radius:8px;padding:10px 12px;overflow-wrap:anywhere;margin:10px 0}
.rules td{font-family:var(--mono);font-size:.82rem;white-space:nowrap}
.rules tr.hit td{background:var(--accent-soft)}
.rules tr.halt td{color:var(--open);font-weight:600}
canvas{display:block;width:100%;background:var(--sunk);border-radius:8px;touch-action:none}
.tape{display:flex;flex-wrap:wrap;gap:1px;margin:8px 0}
.tape i{display:block;width:7px;height:14px;border-radius:1px;background:var(--cell0);border:1px solid var(--line)}
.tape i.o{background:var(--ink);border-color:var(--ink)}
.tape i.h{outline:2px solid var(--head);outline-offset:1px}
.ok{color:var(--kernel);font-weight:600} .bad{color:var(--open);font-weight:700}
.segs{display:grid;grid-template-columns:auto repeat(25,minmax(0,1fr));gap:2px;margin:10px 0;align-items:center}
.segs span{font:600 .68rem var(--mono);color:var(--muted);padding-right:4px}
.segs button{all:unset;box-sizing:border-box;height:18px;border-radius:3px;background:var(--accent-soft);border:1px solid var(--line);cursor:pointer}
.segs button:hover{border-color:var(--accent)} .segs button:focus-visible{outline:2px solid var(--accent);outline-offset:1px}
.segs button.sel{background:var(--accent);outline:2px solid var(--fg);outline-offset:1px} .segs button.last{background:var(--open)}
.big{font:700 clamp(1rem,2.6vw,1.45rem)/1.25 var(--display);overflow-wrap:anywhere}
.hist{font-family:var(--mono);font-size:.8rem;max-height:220px;overflow:auto;background:var(--sunk);border-radius:8px;padding:8px 10px;margin:8px 0}
.hist div{white-space:nowrap}
.hist .near{color:var(--accent);font-weight:600} .hist .halt{color:var(--open);font-weight:700}
select{background:var(--surface);color:var(--fg);border:1px solid var(--line-strong);border-radius:8px;padding:.3em .5em;max-width:100%}
"""

BODY = r"""<body>
<div class="wrap">
<header class="hero">
  <p class="crumb"><a href="../index.html">Busy Beaver Explorer</a> / holdouts / <a href="explainer.html">__M__</a> / the halt</p>
  <span class="eyebrow">Holdout that halts</span>
  <h1>Eighty trillion visits to one exact diagonal</h1>
  <p class="machine-id">__M__</p>
  <p class="lede col">Of the 608 six-state machines bbchallenge left open, this one halts. Its whole run is a two-number recursion A(a, b). Each visit nearly doubles one number at the other's expense, and the machine stops only if a visit lands exactly on <i>b</i> &minus; <i>a</i> = 4 with <i>a</i> even. It does at visit 79,859,656,218,973, and halts after</p>
  <p class="big">346,613,804,468,191,894,895,080,818,748,230,768,977,389 steps</p>
  <p class="small col">about 3.47&middot;10<sup>41</sup>. That the machine halts if and only if the recursion reaches such a visit is proved in Lean <span class="ev k">kernel</span>. Following the recursion to that visit is a computation, done three times in C and once in Coq with <code>native_compute</code> (<a href="#coq">how that proof works</a>; our busycoq pull requests 120 and <a href="https://github.com/ccz181078/busycoq/pull/163">163</a>, not merged) <span class="ev c">computed</span>.</p>
</header>

<section id="rules">
  <span class="eyebrow">The recursion</span>
  <h2>One visit, one rule</h2>
  <div class="col">
  <p>A <em>visit</em> is a moment when the tape reads</p>
  <p class="rule">A(a, b) &nbsp;=&nbsp; 0<sup>&infin;</sup> 1<sup>a</sup> 0 C&gt; 1<sup>b</sup> 0<sup>&infin;</sup></p>
  <p>a block of <i>a</i> ones, a single blank, the head in state C, and a block of <i>b</i> ones. From blank tape the machine reaches A(2, 9) after 52 steps. From each visit it reaches the next by one of these rules, with the exact number of steps (from the bbchallenge wiki, analysis by Racheline; the step counts and the bounds are this project's, and the rules themselves are proved in <code>lean/Rules.lean</code>):</p>
  </div>
  <div class="tw"><table class="rules" id="ruletab">
  <tr><th>kind</th><th>when</th><th>A(a, b) becomes</th><th>steps</th></tr>
  <tr data-k="grow"><td>grow (a even)</td><td>b &ge; a + 3</td><td>A(2a + 4, b &minus; a &minus; 1)</td><td>2a&sup2; + 12a &minus; 1</td></tr>
  <tr data-k="grow"><td>grow (a odd)</td><td>b &ge; a + 4</td><td>A(2a + 3, b &minus; a)</td><td>2a&sup2; + 12a + 13</td></tr>
  <tr data-k="swap"><td>swap</td><td>a &ge; b &ge; 4</td><td>A(a &minus; b + 1, 2b + 3)</td><td>2b&sup2; + b + 5</td></tr>
  <tr data-k="p3"><td>restart</td><td>b = a + 3, a odd</td><td>A(2a + 1, 9)</td><td>2a&sup2; + 12a + 39</td></tr>
  <tr data-k="p2"><td>restart</td><td>b = a + 2</td><td>A(1, 2a + 7)</td><td>2a&sup2; + 9a + 23</td></tr>
  <tr data-k="p1"><td>restart</td><td>b = a + 1</td><td>A(4, 2a + 4)</td><td>2a&sup2; + 5a + 7</td></tr>
  <tr data-k="b2"><td>short</td><td>b = 2</td><td>A(a &minus; 3, 7)</td><td>25</td></tr>
  <tr data-k="halt" class="halt"><td>halt</td><td>b = 3</td><td>halts</td><td>11</td></tr>
  </table></div>
  <div class="col">
  <p>Only one rule can produce <i>b</i> = 3: growing from A(a, a + 4) with <i>a</i> even gives A(2a + 4, 3), and the next visit halts. So the machine halts exactly when the orbit hits that one diagonal (<code>halts_iff_rules</code>).</p>
  </div>

  <div class="panel" id="tmcheck">
    <h3 style="margin-top:0">Check the rules on the machine itself</h3>
    <p class="small">This runs the Turing machine from blank tape in your browser. For each visit it runs exactly the number of steps the rule predicts and compares the whole tape with the predicted A(a, b).</p>
    <div class="controls"><button id="tm1">Next visit</button><button id="tm50">Next 50 visits</button><button id="tmreset">Restart</button></div>
    <div class="tape" id="tmtape"></div>
    <p class="small" id="tmstat"></p>
  </div>
</section>

<section id="orbit">
  <span class="eyebrow">Interactive</span>
  <h2>Walk the orbit</h2>
  <div class="col">
  <p>The bar is the tape's two blocks side by side: <i>a</i> in blue, <i>b</i> in grey, total length <i>s</i> = <i>a</i> + <i>b</i>. The red line is the middle. A grow rule moves the boundary away from the middle by doubling; a swap does the same from the other side. The halt needs the boundary exactly 2 cells left of the middle, with <i>a</i> even.</p>
  </div>
  <div class="panel">
    <div class="controls">
      <button id="st1">+1 visit</button><button id="st10">+10</button><button id="st1k">+1,000</button><button id="st100k">+100,000</button>
      <button id="stnear" title="run to the next visit with 1 &le; b &minus; a &le; 8">to next near visit</button>
      <button id="stback">back to A(2, 9)</button>
    </div>
    <div class="controls"><label for="jump" class="small">Jump to a logged visit:</label> <select id="jump"></select></div>
    <div class="bar" id="bar"><div class="fa" id="fa"></div><div class="mid"></div></div>
    <div class="scale"><span>0</span><span>s/2</span><span>s</span></div>
    <div class="readout">
      <div><b>visit</b><span class="v" id="r_i"></span></div>
      <div><b>A(a, b)</b><span class="v" id="r_ab"></span></div>
      <div><b>b &minus; a</b><span class="v" id="r_d"></span></div>
      <div><b>x = a / (a + b)</b><span class="v" id="r_x"></span></div>
      <div><b>next rule</b><span class="v" id="r_rule"></span></div>
      <div><b>machine steps so far</b><span class="v" id="r_t"></span></div>
    </div>
    <div class="hist" id="hist"></div>
    <canvas id="xs" height="150" aria-label="x = a/(a+b) over the last visits"></canvas>
    <p class="small">The strip shows x = a / (a + b) for the last 300 visits (0 at the bottom, 1 at the top; the dashed line is 1/2).</p>
  </div>
</section>

<section id="doubling">
  <span class="eyebrow">Why it looks random</span>
  <h2>A doubling map in disguise</h2>
  <div class="col">
  <p>Every rule adds a fixed amount to <i>s</i> = <i>a</i> + <i>b</i>: 3 for a grow, 4 for a swap, 6 or 7 for a restart, 2 for the short rule (<code>op_sum</code> in Lean). So <i>s</i> is a clock, about 3.5 per visit. Measured against it, a grow sends <i>a</i> to about 2<i>a</i>, and a swap sends <i>a</i> to about 2<i>a</i> &minus; <i>s</i>. In terms of x = a / s both are</p>
  <p class="rule" style="text-align:center">x &rarr; 2x mod 1 &nbsp;(up to O(1/s))</p>
  <p>The sequence of grows and swaps is the binary expansion of x, with fresh low digits fed in by the small constants +3 and +4. Over the first 10<sup>9</sup> visits, blocks of 12 digits are equidistributed (chi-square 3,956 on 4,095 degrees of freedom, <code>c/abdig.c</code>). The plot below is x<sub>n+1</sub> against x<sub>n</sub> for the first visits of the orbit. The points lie on the two branches of the doubling map.</p>
  </div>
  <div class="panel">
    <div class="controls"><label class="small" for="dn">visits plotted</label><input type="range" id="dn" min="100" max="20000" step="100" value="4000"><span class="small mono" id="dnv"></span></div>
    <canvas id="dm" height="360" aria-label="x(n+1) against x(n)"></canvas>
  </div>
</section>

<section id="near">
  <span class="eyebrow">Near misses</span>
  <h2>43 close calls, then the hit</h2>
  <div class="col">
  <p>A <em>near visit</em> has 1 &le; <i>b</i> &minus; <i>a</i> &le; 8. Most are harmless: <i>b</i> &minus; <i>a</i> = 1, 2, or 3 with <i>a</i> odd restart the orbit at a small value, and the rest grow normally. The chart puts every near visit of the orbit on a logarithmic axis of the visit index. Circles have <i>a</i> even, squares <i>a</i> odd. The red cell is the halting combination. Click a point to jump the walker there.</p>
  </div>
  <div class="panel">
    <canvas id="nc" height="300" aria-label="near visits by visit index and b minus a"></canvas>
    <p class="small" id="ncinfo">Hover or tap a point.</p>
  </div>
  <div class="col">
  <p>Visits with small <i>b</i> &minus; <i>a</i> arrive like a Poisson process in the logarithm of the visit index. Each even value of <i>b</i> &minus; <i>a</i>, 4 included, gets about 0.11 visits with <i>a</i> even per decade (<code>c/abstat.c</code>). The halt came in the 14th decade, which that rate makes unremarkable: the chance of a first hit by then was about 1 &minus; e<sup>&minus;0.11&middot;13.9</sup> &asymp; 0.78. No congruence keeps the orbit off the diagonal either: residues modulo every M tried give the halting class the same share as any other (<code>c/abres.c</code>). Without the run, nobody could say whether it halts. With it, the answer is a single visit.</p>
  </div>
</section>

<section id="steps">
  <span class="eyebrow">Counting the steps</span>
  <h2>From visits to 3.47&middot;10<sup>41</sup> steps</h2>
  <div class="col">
  <p>A visit costs about 2a&sup2; or 2b&sup2; steps, and both numbers grow linearly with the visit index, so the step count after N visits is close to 0.68 N&sup3;. The exact total is the sum of the rule step counts over all 79,859,656,218,974 visits, kept in 256-bit integers by <code>c/abseg.c</code> in 80 segments of 10<sup>12</sup> visits. The chart shows the exact total at each checkpoint (dots) against 0.68 N&sup3; (line).</p>
  </div>
  <div class="panel">
    <canvas id="sc" height="260" aria-label="machine steps against visits"></canvas>
    <p class="small" id="scinfo"></p>
  </div>
</section>

<section id="coq">
  <span class="eyebrow">The Coq proof</span>
  <h2>400 stretches, checked one by one</h2>
  <div class="col">
  <p>A proof in Coq that this machine halts has to follow all 79,859,656,218,974 visits. No tape is simulated for that: a small program works on the pair (<i>a</i>, <i>b</i>) alone, 12, 24 or 36 visits at a time, and Coq proves once and for all that whatever the program accepts is a true run of the rules.</p>
  <p>The run is cut into 400 stretches of 200 billion visits (the last is shorter, about 60 billion). The proof lists the visit at each cut, the <em>checkpoints</em>, and each stretch is a separate check: starting from this checkpoint, the program arrives at the next one. The list does not have to be trusted, because a wrong entry makes the check next to it fail. The proof has three parts:</p>
  <ul>
  <li><code>Orbit.v</code> (619 lines): the program, the proof that it is right, and the 401 checkpoints.</li>
  <li><code>S00.v</code> to <code>S15.v</code> (4 lines each): the long computation, 25 stretches per file. They are separate files only so that they can run at the same time: together they need about 130 to 250 core-hours.</li>
  <li><code>Halt.v</code> (126 lines): the rules proved on the tape, and the conclusion that the machine halts.</li>
  </ul>
  </div>
  <div class="panel">
    <h3 style="margin-top:0">The 400 stretches</h3>
    <p class="small">One row per file, one cell per stretch. Pick a cell to see its two checkpoints. The red cell ends at the halt.</p>
    <div class="segs" id="segs"></div>
    <p class="small" id="seginfo" aria-live="polite"></p>
    <div class="controls"><button id="segwalk">Walk the orbit from this checkpoint</button></div>
  </div>
  <div class="col">
  <p class="small">Where it stands on 28 December 2026: all 400 stretches were checked in Coq for <a href="https://github.com/ccz181078/busycoq/pull/120">pull request 120</a>, one file each (414 files in all), which is not merged. The version described here is <a href="https://github.com/ccz181078/busycoq/pull/163">pull request 163</a>, a shorter rewrite (18 files) opened on 28 December to replace it, with the same program and the same 400 checks. <code>Orbit.v</code> compiles, and <code>Halt.v</code> compiles with the sixteen <code>S</code> results assumed; the <code>S</code> files have not been run in this grouping. 81 of the checkpoints, one every 10<sup>12</sup> visits and the halt, were also reached by the C programs, and they agree.</p>
  </div>
</section>

<section id="checked">
  <span class="eyebrow">Evidence</span>
  <h2>What is proved, and what is computed</h2>
  <div class="tw"><table>
  <tr><th>claim</th><th>how</th><th>level</th></tr>
  <tr><td>The machine halts from blank tape iff the orbit of A(2, 9) reaches some A(a, 3)</td><td><code>halts_iff_rules</code>, <code>lean/Rules.lean</code>, from the frame map of <code>lean/Phases.lean</code></td><td><span class="ev k">kernel</span></td></tr>
  <tr><td>No halt in the first 10<sup>8</sup> visits</td><td><code>no_b3</code>, <code>native_decide</code></td><td><span class="ev c">native</span></td></tr>
  <tr><td>A block of formally applied grows and swaps is a run of the true rules when both numbers stay large</td><td><code>block_ok</code>, <code>lean/Block.lean</code>, no <code>native_decide</code></td><td><span class="ev k">kernel</span></td></tr>
  <tr><td>The orbit reaches A(279508792558980, 3) at visit 79,859,656,218,974</td><td><code>c/abfast.c</code> (blocks of visits, each kept block sound by <code>block_ok</code>); <code>c/abseg.c</code> (one visit at a time, 80 segments that each end at the next checkpoint); <code>c/abrun.c</code> (the last stretch); busycoq PR 120 (400 Coq segments by <code>native_compute</code>) and its shorter version PR 163, not merged</td><td><span class="ev c">computed</span></td></tr>
  <tr><td>The step count 346,613,804,468,191,894,895,080,818,748,230,768,977,389</td><td>52 + the exact sum of the rule step counts, <code>c/abseg_log.txt</code></td><td><span class="ev c">computed</span></td></tr>
  </table></div>
  <p class="small col">More: <a href="explainer.html">the machine's explainer</a> (run it, space-time diagram), <a href="proof-status.html">its proof ledger</a>, and the folder <code>holdouts/__M__/</code> in the repository. This page is written by <code>py/halt_page.py</code>, which checks the rules against both logs before embedding them.</p>
</section>
</div>

<script>
"use strict";
const D=__DATA__;
const $=id=>document.getElementById(id);
const css=n=>getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const fmt=x=>{const s=String(x);return s.replace(/\B(?=(\d{3})+(?!\d))/g,",");};
const B=BigInt;
// ---- the rules, exact (BigInt) ----
function op(a,b){
  if(b===3n&&a>=2n)return {k:"halt",dt:11n};
  if(b===2n&&a>=4n)return {k:"b2",a:a-3n,b:7n,dt:25n};
  if(a>=b&&b>=4n)return {k:"swap",a:a-b+1n,b:2n*b+3n,dt:2n*b*b+b+5n};
  const d=b-a, ev=(a%2n===0n);
  if(ev&&d>=3n)return {k:"grow",a:2n*a+4n,b:b-a-1n,dt:2n*a*a+12n*a-1n};
  if(!ev&&d>=4n)return {k:"grow",a:2n*a+3n,b:b-a,dt:2n*a*a+12n*a+13n};
  if(!ev&&d===3n)return {k:"p3",a:2n*a+1n,b:9n,dt:2n*a*a+12n*a+39n};
  if(d===2n)return {k:"p2",a:1n,b:2n*a+7n,dt:2n*a*a+9n*a+23n};
  if(d===1n)return {k:"p1",a:4n,b:2n*a+4n,dt:2n*a*a+5n*a+7n};
  return {k:"none"};
}
const KN={grow:"grow",swap:"swap",p3:"restart (b = a + 3)",p2:"restart (b = a + 2)",p1:"restart (b = a + 1)",b2:"short (b = 2)",halt:"HALT in 11 steps",none:"outside every rule"};

// ---- the machine itself ----
const TMS="1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC";
const TW=[],TM=[],TN=[];
TMS.split("_").forEach((g,s)=>{for(let r=0;r<2;r++){const t=g.substr(3*r,3);const q=2*s+r;
  if(t[0]==="-"){TN[q]=-1;continue;} TW[q]=+t[0];TM[q]=t[1]==="R"?1:-1;TN[q]=t.charCodeAt(2)-65;}});
let tm=null;
function tmReset(){tm={tape:new Uint8Array(1<<15),p:1<<14,s:0,lo:1<<14,hi:1<<14,t:0,a:null,b:null,n:0,ok:0};
  tmRun(52);tm.a=2n;tm.b=9n;tmShow(tmMatch(2,9));}
function tmRun(n){const T=tm.tape;let p=tm.p,s=tm.s,lo=tm.lo,hi=tm.hi;
  for(let i=0;i<n;i++){const q=2*s+T[p];const ns=TN[q];if(ns<0){tm.p=p;tm.s=s;tm.lo=lo;tm.hi=hi;tm.t+=i;return false;}
    T[p]=TW[q];p+=TM[q];s=ns;if(p<lo)lo=p;if(p>hi)hi=p;}
  tm.p=p;tm.s=s;tm.lo=lo;tm.hi=hi;tm.t+=n;return true;}
function tmMatch(a,b){const T=tm.tape,p=tm.p;if(tm.s!==2)return false;
  for(let x=tm.lo;x<=tm.hi;x++){let want=0;if(x>=p-1-a&&x<p-1)want=1;if(x>=p&&x<p+b)want=1;if(T[x]!==want)return false;}
  return T[p-1]===0;}
function tmShow(ok){const T=tm.tape;let h="";const lo=Math.max(tm.lo,tm.p-260),hi=Math.min(tm.hi,tm.p+260);
  for(let x=lo;x<=hi;x++)h+='<i class="'+(T[x]?"o":"")+(x===tm.p?" h":"")+'"></i>';
  $("tmtape").innerHTML=h;
  $("tmstat").innerHTML="Visit "+fmt(tm.n)+", step "+fmt(tm.t)+": the tape is A("+tm.a+", "+tm.b+") "+(ok?'<span class="ok">as predicted</span>':'<span class="bad">NOT as predicted</span>')+". Visits checked so far: "+fmt(tm.ok)+(tm.n>=200?" (the tape grows; the check stops at 200 visits, about 7&middot;10<sup>6</sup> steps).":".");}
function tmNext(k){for(let j=0;j<k&&tm.n<200;j++){const r=op(tm.a,tm.b);if(r.k!=="grow"&&r.k!=="swap"&&!r.a)return;
  tmRun(Number(r.dt));tm.a=r.a;tm.b=r.b;tm.n++;const ok=tmMatch(Number(r.a),Number(r.b));if(ok)tm.ok++;else{tmShow(false);return;}}
  tmShow(true);}
$("tm1").onclick=()=>tmNext(1);$("tm50").onclick=()=>tmNext(50);$("tmreset").onclick=tmReset;

// ---- the walker ----
let W;const HMAX=400;
function wFrom(i,a,b,t){W={i:B(i),a:B(a),b:B(b),t:t===null?null:B(t),dt:0n,xs:[],hist:[],halted:false};pushX();}
function pushX(){const s=W.a+W.b;W.xs.push(Number(W.a*1000000n/s)/1e6);if(W.xs.length>300)W.xs.shift();}
function logLine(kind){const d=W.b-W.a;const near=d>=1n&&d<=8n;
  W.hist.push('<div class="'+(kind==="halt"?"halt":near?"near":"")+'">'+fmt(W.i)+": A("+fmt(W.a)+", "+fmt(W.b)+")"+(near?"  b − a = "+d:"")+(kind!=="grow"&&kind!=="swap"?"  · "+KN[kind]:"")+"</div>");
  if(W.hist.length>HMAX)W.hist.shift();}
function wStep(n,untilNear){for(let j=0;j<n;j++){if(W.halted)break;const r=op(W.a,W.b);
    if(r.k==="halt"){W.halted=true;W.dt+=11n;if(W.t!==null)W.t+=11n;W.hist.push('<div class="halt">the machine halts 11 steps later (F reads a blank)</div>');break;}
    if(r.k==="none")break;
    W.a=r.a;W.b=r.b;W.i+=1n;W.dt+=r.dt;if(W.t!==null)W.t+=r.dt;pushX();
    const d=W.b-W.a;const near=d>=1n&&d<=8n;
    if(n<=1000||near||r.k!=="grow"&&r.k!=="swap")logLine(op(W.a,W.b).k);
    if(untilNear&&near)break;}
  wShow();}
function wShow(){const s=W.a+W.b;const x=Number(W.a*1000000n/s)/1e6;$("fa").style.width=(100*x)+"%";
  $("r_i").textContent=fmt(W.i);$("r_ab").textContent="A("+fmt(W.a)+", "+fmt(W.b)+")";
  const d=W.b-W.a;$("r_d").innerHTML=fmt(d)+(d===4n&&W.a%2n===0n?' <span class="bad">a even: the halting diagonal</span>':"");
  $("r_x").textContent=x.toFixed(6);
  const r=W.halted?{k:"halt"}:op(W.a,W.b);$("r_rule").innerHTML=W.halted?'<span class="bad">halted</span>':KN[r.k];
  $("r_t").textContent=W.t!==null?fmt(W.t):"+"+fmt(W.dt)+" since the jump (total known only at checkpoints)";
  document.querySelectorAll("#ruletab tr[data-k]").forEach(tr=>tr.classList.toggle("hit",tr.dataset.k===r.k&&(r.k!=="grow"||(tr.rowIndex===1)===(W.a%2n===0n))));
  const h=$("hist");h.innerHTML=W.hist.join("");h.scrollTop=h.scrollHeight;drawXs();}
function drawXs(){const c=$("xs"),g=c.getContext("2d");const w=c.width=c.clientWidth*devicePixelRatio,h=c.height=150*devicePixelRatio;
  g.clearRect(0,0,w,h);g.strokeStyle=css("--line-strong");g.setLineDash([4,4]);g.beginPath();g.moveTo(0,h/2);g.lineTo(w,h/2);g.stroke();g.setLineDash([]);
  g.fillStyle=css("--accent");const n=W.xs.length;for(let k=0;k<n;k++){g.fillRect(k*w/300,(1-W.xs[k])*(h-6)+1,Math.max(2,w/300-1),4);}}
const sel=$("jump");
function opt(v,t){const o=document.createElement("option");o.value=v;o.textContent=t;sel.appendChild(o);}
opt("start","visit 0: A(2, 9), from blank tape after 52 steps");
D.cps.forEach((c,k)=>{if(k>0&&k<D.cps.length-1&&(k%10===0||k===D.cps.length-2))opt("c"+k,"checkpoint, visit "+fmt(c[0])+": A("+fmt(c[1])+", "+fmt(c[2])+")");});
D.near.forEach((n,k)=>opt("n"+k,"near visit "+(k+1)+", visit "+fmt(n[0])+": b − a = "+n[1]+(n[1]===4&&B(n[2])%2n===0n?" with a even (halt)":"")));
function jump(v){if(v==="start"){wFrom(0,2,9,52);}else if(v[0]==="s"){const k=+v.slice(1),c=D.coq[k];wFrom(segV(k),c[0],c[1],null);sel.value="";logLine(op(W.a,W.b).k);wShow();return;}else if(v[0]==="c"){const c=D.cps[+v.slice(1)];wFrom(c[0],c[1],c[2],c[3]);}
  else{const n=D.near[+v.slice(1)];wFrom(n[0],n[2],n[3],null);}
  sel.value=v;logLine(op(W.a,W.b).k);wShow();}
sel.onchange=()=>jump(sel.value);
$("st1").onclick=()=>wStep(1);$("st10").onclick=()=>wStep(10);$("st1k").onclick=()=>wStep(1000);$("st100k").onclick=()=>wStep(100000);
$("stnear").onclick=()=>wStep(2000000,true);$("stback").onclick=()=>jump("start");

// ---- doubling map ----
let DX=null;
function dmData(){if(DX)return;DX=[];let a=2n,b=9n;for(let i=0;i<20001;i++){DX.push(Number(a*1000000n/(a+b))/1e6);const r=op(a,b);a=r.a;b=r.b;}}
function drawDm(){dmData();const n=+$("dn").value;$("dnv").textContent=fmt(n);const c=$("dm"),g=c.getContext("2d");
  const w=c.width=c.clientWidth*devicePixelRatio,h=c.height=360*devicePixelRatio;const m=28*devicePixelRatio;
  g.clearRect(0,0,w,h);g.strokeStyle=css("--line-strong");g.strokeRect(m,m/2,w-1.5*m,h-1.5*m);
  g.fillStyle=css("--muted");g.font=(11*devicePixelRatio)+"px sans-serif";g.fillText("x(n) →",w-m*3,h-m/4);g.fillText("x(n+1)",2,m/2+10*devicePixelRatio);
  g.strokeStyle=css("--open");g.globalAlpha=.35;g.beginPath();g.moveTo(m,h-m);g.lineTo(m+(w-1.5*m)/2,m/2);g.moveTo(m+(w-1.5*m)/2,h-m);g.lineTo(w-m/2,m/2);g.stroke();g.globalAlpha=1;
  g.fillStyle=css("--accent");const r=Math.max(1.5,2*devicePixelRatio);
  for(let k=0;k<n;k++){const X=m+DX[k]*(w-1.5*m),Y=h-m-DX[k+1]*(h-1.5*m);g.fillRect(X-r/2,Y-r/2,r,r);}}
$("dn").oninput=drawDm;

// ---- near visits chart ----
let NP=[];
function drawNear(hl){const c=$("nc"),g=c.getContext("2d");const dp=devicePixelRatio;const w=c.width=c.clientWidth*dp,h=c.height=300*dp;
  const ml=34*dp,mb=28*dp,mt=10*dp,mr=12*dp;const X=l=>ml+(l/14.2)*(w-ml-mr),Y=d=>mt+(8.5-d)/8*(h-mt-mb);
  g.clearRect(0,0,w,h);g.font=(11*dp)+"px sans-serif";g.fillStyle=css("--muted");
  for(let e=0;e<=14;e+=2){g.fillText("10^"+e,X(e)-8*dp,h-8*dp);g.strokeStyle=css("--line");g.beginPath();g.moveTo(X(e),mt);g.lineTo(X(e),h-mb);g.stroke();}
  for(let d=1;d<=8;d++){g.fillText(String(d),8*dp,Y(d)+4*dp);}
  g.fillStyle=css("--open-bg");g.fillRect(ml,Y(4)-12*dp,w-ml-mr,24*dp);g.fillStyle=css("--open");g.fillText("b − a = 4, a even: halt",X(0.1),Y(4)-14*dp);
  NP=[];D.near.forEach((n,k)=>{const l=Math.log10(n[0]+1),x=X(l),y=Y(n[1]),ev=B(n[2])%2n===0n;const last=k===D.near.length-1;
    g.fillStyle=last?css("--open"):ev?css("--accent"):css("--fg2");const r=(last?7:4.5)*dp*(hl===k?1.5:1);
    g.beginPath();if(ev)g.arc(x,y,r,0,7);else g.rect(x-r,y-r,2*r,2*r);g.fill();NP.push([x,y,k]);});
  g.fillStyle=css("--muted");g.fillText("visit index (log scale) →",w-170*dp,mt+12*dp);}
function nearAt(ev){const c=$("nc"),R=c.getBoundingClientRect(),x=(ev.clientX-R.left)*devicePixelRatio,y=(ev.clientY-R.top)*devicePixelRatio;
  let best=null,bd=1e9;for(const p of NP){const d=Math.hypot(p[0]-x,p[1]-y);if(d<bd){bd=d;best=p[2];}}return bd<16*devicePixelRatio?best:null;}
function nearInfo(k){const n=D.near[k];const ev=B(n[2])%2n===0n;const r=op(B(n[2]),B(n[3]));
  return "Near visit "+(k+1)+" of "+D.near.length+": visit "+fmt(n[0])+", A("+fmt(n[2])+", "+fmt(n[3])+"), b − a = "+n[1]+", a "+(ev?"even":"odd")+". Next: "+KN[r.k]+(r.k==="grow"&&r.b===3n?", which lands on b = 3: the halt.":".");}
$("nc").onmousemove=ev=>{const k=nearAt(ev);if(k!==null){$("ncinfo").textContent=nearInfo(k);drawNear(k);}};
$("nc").onclick=ev=>{const k=nearAt(ev);if(k!==null){jump("n"+k);$("orbit").scrollIntoView({behavior:"smooth"});}};

// ---- the 400 stretches of the Coq proof ----
const segV=k=>k<400?k*2e11:D.near[D.near.length-1][0]+1;
let SG=0;
function segShow(k){const B_=$("segs").querySelectorAll("button");B_[SG].classList.remove("sel");B_[SG].setAttribute("aria-pressed","false");SG=k;B_[k].classList.add("sel");B_[k].setAttribute("aria-pressed","true");
  const p=D.coq[k],q=D.coq[k+1],v=segV(k),w=segV(k+1);
  $("seginfo").innerHTML="Stretch "+k+", file <code>S"+String(Math.floor(k/25)).padStart(2,"0")+".v</code>: from visit "+fmt(v)+", A("+fmt(p[0])+", "+fmt(p[1])+"), to visit "+fmt(w)+", A("+fmt(q[0])+", "+fmt(q[1])+")"+(k===399?', where <i>b</i> = 3: <span class="bad">the halt</span>.':".");}
{let h="";for(let k=0;k<400;k++){if(k%25===0)h+="<span>S"+String(k/25).padStart(2,"0")+"</span>";h+='<button type="button" aria-pressed="false" aria-label="stretch '+k+'"'+(k===399?' class="last"':"")+"></button>";}
$("segs").innerHTML=h;$("segs").querySelectorAll("button").forEach((b,k)=>b.onclick=()=>segShow(k));segShow(0);}
$("segwalk").onclick=()=>{jump("s"+SG);$("orbit").scrollIntoView({behavior:"smooth"});};

// ---- steps chart ----
function drawSteps(){const c=$("sc"),g=c.getContext("2d");const dp=devicePixelRatio;const w=c.width=c.clientWidth*dp,h=c.height=260*dp;
  const ml=44*dp,mb=26*dp,mt=10*dp,mr=12*dp;const N=8e13,TT=3.6e41;const X=n=>ml+n/N*(w-ml-mr),Y=t=>h-mb-t/TT*(h-mt-mb);
  g.clearRect(0,0,w,h);g.font=(11*dp)+"px sans-serif";g.fillStyle=css("--muted");
  for(let k=0;k<=8;k+=2){g.fillText(k+"·10^13",X(k*1e13)-14*dp,h-8*dp);}
  for(let k=0;k<=3;k++){g.fillText(k+"e41",4*dp,Y(k*1e41)+4*dp);}
  g.strokeStyle=css("--open");g.beginPath();for(let k=0;k<=100;k++){const n=k/100*N;const t=0.6806*n*n*n;k?g.lineTo(X(n),Y(t)):g.moveTo(X(n),Y(t));}g.stroke();
  g.fillStyle=css("--accent");for(const c2 of D.cps){g.beginPath();g.arc(X(c2[0]),Y(Number(c2[3])),2.6*dp,0,7);g.fill();}
  const last=D.cps[D.cps.length-1];$("scinfo").innerHTML="Last point: the halt, visit "+fmt(last[0])+", step "+fmt(last[3])+". At that point 0.6806&middot;N&sup3; would give "+(0.6806*Math.pow(last[0],3)).toExponential(3)+".";}

tmReset();jump("start");drawDm();drawNear(null);drawSteps();
addEventListener("resize",()=>{drawXs();drawDm();drawNear(null);drawSteps();});
matchMedia("(prefers-color-scheme: dark)").addEventListener("change",()=>{drawXs();drawDm();drawNear(null);drawSteps();});
</script>
</body>
</html>
"""


def main():
    near, resets, cps = read_logs()
    nn, nr = check(near, resets, cps)
    data = {"near": near, "resets": resets, "cps": cps, "coq": read_coq(cps)}
    page = hand_style.head(
        "The halt / " + M,
        "The six-state holdout " + M + " halts after about 3.47e41 steps: its A(a, b) orbit, visit by visit, "
        "with its near misses and the visit that lands on the halting diagonal.",
        EXTRA_CSS) + BODY.replace("__M__", M).replace("__DATA__", json.dumps(data, separators=(",", ":")))
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        f.write(page)
    print(f"checked {nn} near visits and {nr} resets against the rules; wrote {os.path.relpath(OUT, REPO)} "
          f"({len(page):,} bytes)")


if __name__ == "__main__":
    main()
