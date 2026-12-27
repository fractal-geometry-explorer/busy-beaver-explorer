"""Interactive round map for the explainer of 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC.

The panel iterates the map `next` of lean/Round.lean from (8, 1) in the browser and plots the counter k round by
round: the number m grows by 4/3, its remainder mod 3 moves k by -1 or +1, and only k = 0 with m = 2 mod 3 halts.

  python3 holdouts/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC/py/widget.py write    put the section into status.json
  python3 holdouts/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC/py/widget.py check N  compare the page's map with orbit.py (node)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SID = "walk-live"

# next (m, k) of lean/Round.lean; null for a halt. k - 1 is truncated at 0 as in Lean's Nat.
CORE = r"""
function wkNext(m, k) {
  var t = m / 3n, r = m % 3n;
  if (r === 0n) return [4n * t + 4n, k > 0n ? k - 1n : 0n, 0];
  if (r === 1n) return [4n * t + 4n, k + 1n, 1];
  if (k === 0n) return null;
  return [4n * t + 5n, k + 1n, 2];
}
"""

UI = r"""
(function () {
  var box = document.getElementById("wkw");
  var m, k, n, ks, cnt, halted, low;
  function fmt(x) { var s = x.toString(); return s.length > 30 ? s.slice(0, 10) + "&hellip;" + s.slice(-10) : s.replace(/\B(?=(\d{3})+(?!\d))/g, ","); }
  function reset() { m = 8n; k = 1n; n = 0; ks = [1]; cnt = [0, 0, 0]; halted = false; low = null; draw(); }
  function go(s) {
    for (var j = 0; j < s && !halted; j++) {
      var g = wkNext(m, k);
      if (g === null) { halted = true; break; }
      m = g[0]; k = g[1]; cnt[g[2]]++; n++; ks.push(Number(k));
      if (n >= 20 && (low === null || Number(k) < low[1])) low = [n, Number(k)];
    }
    draw();
  }
  function plot() {
    var W = 640, H = 180, P = 34, B = H - 22, top = 12, mx = 1, j, s = "", step = Math.max(1, Math.floor(ks.length / 1500)), pts = [];
    ks.forEach(function (v) { if (v > mx) mx = v; });
    for (j = 0; j < ks.length; j += step) pts.push((P + (W - 6 - P) * j / Math.max(ks.length - 1, 1)).toFixed(1) + "," + (B - (B - top) * ks[j] / mx).toFixed(1));
    s += '<svg viewBox="0 0 ' + W + " " + H + '" style="width:100%;max-width:640px;height:auto;font:11px ui-monospace,monospace">';
    s += '<line x1="' + P + '" y1="' + B + '" x2="' + (W - 6) + '" y2="' + B + '" stroke="var(--open)" stroke-dasharray="4 3"/>';
    s += '<text x="' + (W - 6) + '" y="' + (B - 4) + '" text-anchor="end" fill="var(--open)">k = 0: a round with m = 2 mod 3 halts here</text>';
    s += '<polyline points="' + pts.join(" ") + '" fill="none" stroke="var(--fg2)" stroke-width="1.5"/>';
    s += '<text x="2" y="' + (top + 4) + '" fill="var(--muted)">' + mx + '</text><text x="2" y="' + (B + 4) + '" fill="var(--muted)">0</text>';
    s += '<text x="' + P + '" y="' + (H - 4) + '" fill="var(--muted)">round 0</text><text x="' + (W - 6) + '" y="' + (H - 4) + '" fill="var(--muted)" text-anchor="end">round ' + n + "</text></svg>";
    return s;
  }
  function draw() {
    var h = "", r = Number(m % 3n), tot = cnt[0] + cnt[1] + cnt[2];
    h += '<div class="tapeform" style="font:13px ui-monospace,monospace;margin:4px 0 8px">D&gt; 110 (10)<sup>m</sup> (110)<sup>k</sup> &nbsp; with m = <b>' + fmt(m) + "</b> (" +
      m.toString(2).length + " bits, m mod 3 = " + r + "), k = <b>" + k + "</b></div>";
    h += plot();
    h += '<p class="small">Round <b>' + n + "</b>" + (tot ? " &middot; m mod 3 was 0, 1, 2 in " + cnt.map(function (c) { return (100 * c / tot).toFixed(1) + "%"; }).join(", ") + " of the rounds" : "") +
      (low ? " &middot; lowest k after round 20: " + low[1] + " (round " + low[0] + ")" : "") + (halted ? " &middot; <b>k = 0 and m = 2 mod 3: the machine halts</b>" : "") + "</p>";
    h += '<div class="controls">' + [[1, "Next round"], [10, "&times;10"], [100, "&times;100"], [1000, "&times;1,000"], [10000, "&times;10,000"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") + '<button type="button" data-reset="1">Start over</button></div>';
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k); }; });
    box.querySelector("[data-reset]").onclick = reset;
  }
  reset();
})();
"""

HTML = [
    '<div class="col"><p>This panel runs the round map in your browser from (8, 1), the round end the machine reaches',
    'after 280 steps. Each round multiplies m by about 4/3, and the remainder of m mod 3 moves the counter k: down by',
    'one for 0, up by one for 1 or 2. The remainders look like fair dice, and two of the three faces move k up, so k is a walk',
    'that drifts away from zero. The machine halts only if k reaches 0 and the next remainder is 2. Watch the first',
    'rounds, where k is small, and then how far from 0 the walk wanders after a few thousand rounds.</p></div>',
    '<div class="panel" id="wkw"></div>',
    '<div class="col"><p class="small">The panel computes <code>next</code> of <code>lean/Round.lean</code>, and Lean proves that',
    'the machine follows it and halts exactly when the orbit of (8, 1) reaches (3t+2, 0). <code>py/widget.py check</code>',
    'compares the panel\'s code with <code>py/orbit.py</code>.</p></div>',
]


def section():
    return {"id": SID, "eyebrow": "Try it", "heading": "The walk of the counter, round by round",
            "html": HTML + ["<script>" + CORE + UI + "</script>"]}


def write():
    p = os.path.join(HERE, "..", "status.json")
    raw = open(p).read()
    d = json.loads(raw)
    ex = d["explainer"]
    secs = [s for s in ex.get("sections", []) if s["id"] != SID]
    k = next((i + 1 for i, s in enumerate(secs) if s["heading"].startswith("The map on round ends")), len(secs))
    secs.insert(k, section())
    ex["sections"] = secs
    ind = 1 if raw.startswith('{\n "') else 2
    open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
    print("section", SID, "written at position", k)


def check(N):
    js = CORE + r"""
var m = 8n, k = 1n, out = [];
for (var j = 0; j < %d; j++) { var g = wkNext(m, k); if (g === null) { out.push("halt"); break; } m = g[0]; k = g[1]; out.push(m + " " + k); }
console.log(out.join("\n"));
""" % N
    got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.split("\n")
    m, k = 8, 1
    for j in range(N):
        t, r = divmod(m, 3)
        if r == 0:
            m, k = 4 * t + 4, max(k - 1, 0)
        elif r == 1:
            m, k = 4 * t + 4, k + 1
        else:
            assert k > 0
            m, k = 4 * t + 5, k + 1
        if got[j] != f"{m} {k}":
            sys.exit(f"round {j + 1} differs")
    print(f"the page's map agrees with orbit.py's map for the first {N} rounds")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
