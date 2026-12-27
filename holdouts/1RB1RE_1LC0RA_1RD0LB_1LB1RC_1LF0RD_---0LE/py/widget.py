"""Interactive ruler for the explainer of 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE.

The panel iterates the proved map next(n) = 3n - 2c_i + i + 3 (c_i < n < c_(i+1), a halt at n = c_(i+1),
c_i = 10*2^i - i - 7; lean next_closed, next_halt) in the browser, shows where n sits between its two thresholds and
plots that position round by round, for the three machines that follow this map (from 1, 4 and 10).

  python3 holdouts/1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE/py/widget.py write    put the section into status.json
  python3 holdouts/1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE/py/widget.py check N  compare the page's map with orbit.py (node)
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
function rlC(i) { return (i >= 0n ? (10n << i) : 5n) - i - 7n; }
function rlLevel(n) {
  var i = BigInt(Math.max(-1, n.toString(2).length - 5));
  while (rlC(i + 1n) < n) i += 1n;
  while (rlC(i) >= n) i -= 1n;
  return i;
}
// [next n or null for a halt, level i]
function rlNext(n) {
  var i = rlLevel(n);
  if (n === rlC(i + 1n)) return [null, i];
  return [3n * n - 2n * rlC(i) + i + 3n, i];
}
"""

UI = r"""
(function () {
  var box = document.getElementById("rlw");
  var STARTS = [["1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE (this machine)", 1n],
                ["1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE", 4n],
                ["1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE", 10n]];
  var which = 0, n, k, pts, halted, best;
  function fmt(x) { var s = x.toString(); return s.length > 40 ? s.slice(0, 12) + "&hellip;" + s.slice(-12) + " (" + s.length + " digits)" : s.replace(/\B(?=(\d{3})+(?!\d))/g, ","); }
  function frac(n, i) {  // where n sits between c_i and c_(i+1), as a number in (0, 1]
    var lo = rlC(i), w = rlC(i + 1n) - lo;
    return Number(((n - lo) * 1000000n) / w) / 1000000;
  }
  function reset() { n = STARTS[which][1]; k = 0; pts = [frac(n, rlLevel(n))]; halted = false; best = null; draw(); }
  function go(m) {
    for (var j = 0; j < m && !halted; j++) {
      var r = rlNext(n);
      if (r[0] === null) { halted = true; break; }
      n = r[0]; k++;
      var p = frac(n, rlLevel(n)); pts.push(p);
      if (best === null || p > best[1]) best = [k, p];
    }
    draw();
  }
  function plot() {
    var W = 640, H = 170, P = 30, m = Math.max(pts.length - 1, 1), s = "";
    s += '<svg viewBox="0 0 ' + W + " " + H + '" style="width:100%;max-width:640px;height:auto;font:11px ui-monospace,monospace">';
    s += '<line x1="' + P + '" y1="18" x2="' + (W - 6) + '" y2="18" stroke="var(--open)" stroke-dasharray="4 3"/>';
    s += '<text x="' + (W - 6) + '" y="11" text-anchor="end" fill="var(--open)">the next threshold: landing exactly here halts</text>';
    s += '<line x1="' + P + '" y1="' + (H - 20) + '" x2="' + (W - 6) + '" y2="' + (H - 20) + '" stroke="var(--line-strong)"/>';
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
    var i = rlLevel(n), lo = rlC(i), hi = rlC(i + 1n), p = pts[pts.length - 1], h = "";
    h += '<p><label>Machine: <select data-m="1">' + STARTS.map(function (s, j) {
      return '<option value="' + j + '"' + (j === which ? " selected" : "") + ">" + s[0] + " (from n = " + s[1] + ")</option>"; }).join("") + "</select></label></p>";
    h += '<div style="position:relative;height:46px;margin:10px 0 4px;border-radius:6px;background:var(--sunk);border:1px solid var(--line)">' +
      '<div style="position:absolute;left:0;top:0;bottom:0;width:' + (100 * p).toFixed(2) + '%;background:var(--kernel-bg);border-radius:6px 0 0 6px"></div>' +
      '<div style="position:absolute;top:-4px;bottom:-4px;left:calc(' + (100 * p).toFixed(2) + '% - 1px);width:2px;background:var(--ink)"></div>' +
      '<div style="position:absolute;right:-1px;top:-4px;bottom:-4px;width:3px;background:var(--open)"></div></div>';
    h += '<div class="small" style="display:flex;justify-content:space-between"><span>c<sub>' + i + "</sub> = " + fmt(lo) + "</span><span>c<sub>" + (i + 1n) + "</sub> = " + fmt(hi) + " (halt)</span></div>";
    h += '<p class="small">Round <b>' + k + "</b> &middot; n = <b>" + fmt(n) + "</b> &middot; level " + i + " &middot; " + (100 * p).toFixed(3) +
      "% of the way to the threshold, " + fmt(hi - n) + " short" + (halted ? " &middot; <b>it landed on the threshold: the machine halts</b>" : "") +
      (best ? " &middot; closest so far: " + (100 * best[1]).toFixed(3) + "% in round " + best[0] : "") + "</p>";
    h += plot();
    h += '<div class="controls">' + [[1, "Next round"], [10, "&times;10"], [100, "&times;100"], [1000, "&times;1,000"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") + '<button type="button" data-reset="1">Start over</button></div>';
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k); }; });
    box.querySelector("[data-reset]").onclick = reset;
    box.querySelector("select").onchange = function (e) { which = +e.target.value; reset(); };
  }
  reset();
})();
"""

HTML = [
    '<div class="col"><p>This panel runs the map in your browser. The bar is the current level, from the threshold',
    'c<sub>i</sub> on the left to c<sub>i+1</sub> on the right, and the line is where n sits. Each round triples n and',
    'takes off a power of two, so n climbs through a level in a few rounds and then jumps into the next one. The machine',
    'halts only if n lands <em>exactly</em> on the right end. The plot keeps the position of every round: the points come',
    'near the top line again and again, but never onto it. The menu switches to the two other machines that follow',
    'this same map from another start; because the map is one-to-one, at most one of the three can ever halt.</p></div>',
    '<div class="panel" id="rlw"></div>',
    '<div class="col"><p class="small">The panel uses the closed form <code>next(n) = 3n &minus; 2c<sub>i</sub> + i + 3</code>,',
    'proved in Lean for every n (<code>next_closed</code>, <code>next_halt</code>), and Lean proves that the machine follows',
    'the map from S 1 (<code>halts_iff</code>). <code>py/widget.py check</code> compares the panel\'s code with',
    '<code>py/orbit.py</code>.</p></div>',
]


def section():
    return {"id": SID, "eyebrow": "Try it", "heading": "The ruler, round by round",
            "html": HTML + ["<script>" + CORE + UI + "</script>"]}


def write():
    p = os.path.join(HERE, "..", "status.json")
    raw = open(p).read()
    d = json.loads(raw)
    ex = d["explainer"]
    secs = [s for s in ex.get("sections", []) if s["id"] != SID]
    k = next((i + 1 for i, s in enumerate(secs) if s["heading"].startswith("Triple")), len(secs))
    secs.insert(k, section())
    ex["sections"] = secs
    ind = 1 if raw.startswith('{\n "') else 2
    open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
    print("section", SID, "written at position", k)


def check(N):
    out = []
    for start in (1, 4, 10):
        js = CORE + r"""
var n = %dn, out = [];
for (var k = 0; k < %d; k++) { var r = rlNext(n); if (r[0] === null) { out.push("halt"); break; } n = r[0]; out.push(n.toString()); }
console.log(out.join("\n"));
""" % (start, N)
        got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.split("\n")
        n = start
        for k in range(N):
            n = orbit.f(n)
            want = "halt" if n is None else str(n)
            if got[k] != want:
                sys.exit(f"start {start}, round {k + 1} differs")
            if n is None:
                break
        out.append(start)
    print(f"the page's map agrees with orbit.py for {N} rounds from each of", out)


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
