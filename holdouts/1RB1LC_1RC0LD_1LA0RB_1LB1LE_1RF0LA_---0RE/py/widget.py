"""Interactive ruler for the explainer of 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE.

The panel iterates the round map `next` of lean/Orbit.lean in the browser: from N, j doublings leave a remainder
m_j = N + 10 - 10*2^j + 2j (j the least with 20*2^j > N + 12 + 2j); the machine halts if m_j = 0, else the next round
starts at N' = 3N + 24 + 6j - 20*2^j. It shows where m sits in its range [0, 10*2^j) and plots that per round.

  python3 holdouts/1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE/py/widget.py write    put the section into status.json
  python3 holdouts/1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE/py/widget.py check N  compare the page's map with orbit.py (node)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import orbit  # noqa: E402

SID = "ruler-live"

CORE = r"""
function rlJ(N) {
  var j = BigInt(Math.max(1, (N + 12n).toString(2).length - 6));
  while (j > 1n && 20n * (1n << (j - 1n)) > N + 12n + 2n * (j - 1n)) j -= 1n;
  while (!(20n * (1n << j) > N + 12n + 2n * j)) j += 1n;
  return j;
}
// [m, next N or null for a halt, j]
function rlStep(N) {
  var j = rlJ(N), m = N + 10n - 10n * (1n << j) + 2n * j;
  return [m, m === 0n ? null : 3n * N + 24n + 6n * j - 20n * (1n << j), j];
}
"""
UI = r"""
(function () {
  var box = document.getElementById("rlw");
  var n, k, pts, halted, best, cur;
  function fmt(x) { var s = x.toString(); return s.length > 40 ? s.slice(0, 12) + "&hellip;" + s.slice(-12) + " (" + s.length + " digits)" : s.replace(/\B(?=(\d{3})+(?!\d))/g, ","); }
  function frac(r) { return Number((r[0] * 1000000n) / (10n * (1n << r[2]))) / 1000000; }
  function reset() { n = 22n; k = 0; cur = rlStep(n); pts = [frac(cur)]; halted = false; best = null; draw(); }
  function go(s) {
    for (var j = 0; j < s && !halted; j++) {
      if (cur[1] === null) { halted = true; break; }
      n = cur[1]; k++; cur = rlStep(n);
      var p = frac(cur); pts.push(p);
      if (best === null || p < best[1]) best = [k, p];
    }
    draw();
  }
  function plot() {
    var W = 640, H = 170, P = 30, m = Math.max(pts.length - 1, 1), s = "";
    s += '<svg viewBox="0 0 ' + W + " " + H + '" style="width:100%;max-width:640px;height:auto;font:11px ui-monospace,monospace">';
    s += '<line x1="' + P + '" y1="' + (H - 20) + '" x2="' + (W - 6) + '" y2="' + (H - 20) + '" stroke="var(--open)" stroke-dasharray="4 3"/>';
    s += '<text x="' + (W - 6) + '" y="' + (H - 24) + '" text-anchor="end" fill="var(--open)">m = 0: the machine halts</text>';
    s += '<line x1="' + P + '" y1="18" x2="' + (W - 6) + '" y2="18" stroke="var(--line-strong)"/>';
    s += '<text x="2" y="22" fill="var(--muted)">1</text><text x="2" y="' + (H - 17) + '" fill="var(--muted)">0</text>';
    var step = Math.max(1, Math.floor(pts.length / 2000));
    for (var j = 0; j < pts.length; j += step) {
      var x = P + (W - 6 - P) * j / m, y = (H - 20) - (H - 38) * pts[j];
      s += '<circle cx="' + x.toFixed(1) + '" cy="' + y.toFixed(1) + '" r="' + (pts.length > 300 ? 1.2 : 2.2) + '" fill="var(--fg2)"/>';
    }
    s += '<text x="' + P + '" y="' + (H - 4) + '" fill="var(--muted)">round 0</text><text x="' + (W - 6) + '" y="' + (H - 4) + '" fill="var(--muted)" text-anchor="end">round ' + (pts.length - 1) + "</text></svg>";
    return s;
  }
  function draw() {
    var p = pts[pts.length - 1], h = "", W2 = 10n * (1n << cur[2]);
    h += '<div style="position:relative;height:46px;margin:10px 0 4px;border-radius:6px;background:var(--sunk);border:1px solid var(--line)">' +
      '<div style="position:absolute;left:0;top:0;bottom:0;width:' + (100 * p).toFixed(2) + '%;background:var(--kernel-bg);border-radius:6px 0 0 6px"></div>' +
      '<div style="position:absolute;top:-4px;bottom:-4px;left:calc(' + (100 * p).toFixed(2) + '% - 1px);width:2px;background:var(--ink)"></div>' +
      '<div style="position:absolute;right:-1px;top:-4px;bottom:-4px;width:3px;background:var(--open);left:-1px;right:auto"></div></div>';
    h += '<div class="small" style="display:flex;justify-content:space-between"><span>m = 0 (halt)</span><span>10&middot;2<sup>j</sup> = ' + fmt(W2) + "</span></div>";
    h += '<p class="small">Round <b>' + k + "</b> &middot; N = <b>" + fmt(n) + "</b> &middot; j = " + cur[2] + " doublings &middot; remainder m = <b>" + fmt(cur[0]) + "</b>, " + (100 * p).toFixed(3) +
      "% of its range" + (halted ? " &middot; <b>m = 0: the machine halts</b>" : "") +
      (best ? " &middot; lowest so far: " + (100 * best[1]).toFixed(3) + "% in round " + best[0] : "") + "</p>";
    h += plot();
    h += '<div class="controls">' + [[1, "Next round"], [10, "&times;10"], [100, "&times;100"], [1000, "&times;1,000"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") + '<button type="button" data-reset="1">Start over</button></div>';
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k); }; });
    box.querySelector("[data-reset]").onclick = reset;
  }
  reset();
})();
"""

HTML = [
    '<div class="col"><p>This panel runs the round map in your browser from N = 22, the first round from blank tape.',
    'A round doubles a block of pairs j times, paid for by the N ones, and what is left over, m, sets the next N:',
    'N\' = 3N + 24 + 6j &minus; 20&middot;2<sup>j</sup>. The bar is the range of m, from 0 on the left to 10&middot;2<sup>j</sup>',
    'on the right, and the line is where m fell. The machine halts only if m is <em>exactly</em> 0. The plot keeps every',
    'round: m comes near 0 now and then, but never onto it. This is the map of',
    '<a href="../1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE/explainer.html">1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE</a> in other',
    'coordinates, and that page shows the three machines that share it side by side.</p></div>',
    '<div class="panel" id="rlw"></div>',
    '<div class="col"><p class="small">The panel computes <code>next</code> of <code>lean/Orbit.lean</code>, and Lean proves',
    'that the machine follows it and halts exactly when the orbit of 22 hits a halt. <code>py/widget.py check</code>',
    'compares the panel\'s code with <code>py/orbit.py</code>.</p></div>',
]


def section():
    return {"id": SID, "eyebrow": "Try it", "heading": "The remainder, round by round",
            "html": HTML + ["<script>" + CORE + UI + "</script>"]}


def write():
    p = os.path.join(HERE, "..", "status.json")
    raw = open(p).read()
    d = json.loads(raw)
    ex = d["explainer"]
    secs = [s for s in ex.get("sections", []) if s["id"] != SID]
    k = next((i + 1 for i, s in enumerate(secs) if s["heading"].startswith("The round map")), len(secs))
    secs.insert(k, section())
    ex["sections"] = secs
    ind = 1 if raw.startswith('{\n "') else 2
    open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
    print("section", SID, "written at position", k)


def check(N):
    js = CORE + r"""
var n = 22n, out = [];
for (var k = 0; k < %d; k++) { var r = rlStep(n); out.push(r[0] + " " + r[2]); if (r[1] === null) break; n = r[1]; }
console.log(out.join("\n"));
""" % N
    got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.split("\n")
    n = 22
    for k in range(N):
        m, n2, j = orbit.step(n)
        if got[k] != f"{m} {j}":
            sys.exit(f"round {k + 1} differs")
        if n2 is None:
            break
        n = n2
    print(f"the page's map agrees with orbit.py for {N} rounds from N = 22")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
