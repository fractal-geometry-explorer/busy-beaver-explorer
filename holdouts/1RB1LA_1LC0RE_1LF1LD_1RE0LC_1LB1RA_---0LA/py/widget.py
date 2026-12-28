"""Interactive countdown for the explainer of 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA.

The panel iterates `next` of lean/Reset.lean (next_map in model.py) from (4, 4, t = 3) in the browser: while the
countdown c is at least 2 a step takes x to floor(3x/2) + 7 and c to c - 2; at c = 0 or 1 a reset either halts or
starts a new countdown about as long as x.

  python3 holdouts/1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA/py/widget.py write    put the section into status.json
  python3 holdouts/1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA/py/widget.py check    compare the page's map with model.py (node)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import model  # noqa: E402

SID = "countdown-live"

# next of lean/Reset.lean on [x, c, six]; null for a halt
CORE = r"""
function cdNext(x, c, six) {
  var t = six ? 6n : 3n, b, y;
  if (c >= 2n) return [3n * x / 2n + 7n, c - 2n, six];
  if (c === 0n) {
    b = 3n * (x / 2n) + 7n + t;
    if (x % 2n === 0n) return b % 2n === 0n ? null : [4n, (b - 5n) / 2n, false];
    return b % 2n === 0n ? [6n, (b - 8n) / 2n, false] : [5n, (b - 5n) / 2n, false];
  }
  if (!six) {
    b = 3n * (x / 2n) + 7n;
    if (x % 2n === 0n) return b % 2n === 0n ? null : [4n, (b - 3n) / 2n, true];
    return b % 2n === 0n ? [6n, (b - 6n) / 2n, true] : [5n, (b - 3n) / 2n, true];
  }
  y = 3n * (x / 2n) + 7n + x % 2n;
  return [3n * y / 2n + 4n, 1n, false];
}
"""

UI = r"""
(function () {
  var box = document.getElementById("cdw");
  var s, n, phase, log, halted;
  function fmt(v) { var z = v.toString(); return z.length > 30 ? z.slice(0, 10) + "&hellip;" + z.slice(-10) + " (" + z.length + " digits)" : z.replace(/\B(?=(\d{3})+(?!\d))/g, ","); }
  function reset() { s = [4n, 4n, false]; n = 0; phase = 0; halted = false; log = ["phase 0 starts: x = 4, countdown c = 4, t = 3"]; draw(); }
  function one() {
    var was = s[1], g = cdNext(s[0], s[1], s[2]);
    if (g === null) { halted = true; log.push("reset at x = " + fmt(s[0]) + ": <b>the machine halts</b>"); return false; }
    s = g; n++;
    if (was < 2n && s[1] >= 2n) { phase++; log.push("reset: phase " + phase + " starts with x = " + fmt(s[0]) + ", countdown c = " + fmt(s[1]) + ", t = " + (s[2] ? 6 : 3)); }
    return true;
  }
  function go(k) { for (var j = 0; j < k && !halted && one(); j++); draw(); }
  function toEnd() { var cap = 200000; while (!halted && s[1] >= 2n && cap-- > 0) one(); draw(); }
  function bar(label, v, max) {
    var d = v.toString().length;
    return '<div style="display:grid;grid-template-columns:7em 1fr;gap:8px;align-items:center;margin:4px 0"><span class="small">' + label + "</span>" +
      '<span style="background:var(--sunk);border-radius:4px;height:16px;position:relative;display:block"><i style="position:absolute;left:0;top:0;bottom:0;width:' +
      (100 * d / max).toFixed(1) + '%;background:var(--fg2);border-radius:4px"></i></span></div>';
  }
  function draw() {
    var dx = s[0].toString().length, dc = s[1].toString().length, max = Math.max(dx, dc, 4), h = "";
    var left = s[1] >= 2n ? (s[1] - s[1] % 2n) / 2n : 0n, big = left > 200000n;
    h += '<div class="tapeform" style="font:13px ui-monospace,monospace;margin:4px 0 8px">x = <b>' + fmt(s[0]) + "</b> &middot; countdown c = <b>" + fmt(s[1]) + "</b> &middot; t = " + (s[2] ? 6 : 3) + "</div>";
    h += bar("x, digits", s[0], max) + bar("c, digits", s[1], max);
    h += '<p class="small">Step <b>' + n + "</b> of the map &middot; phase " + phase + (s[1] >= 2n ? " &middot; " + fmt(left) + " steps to the end of this countdown" : " &middot; a reset comes next") + (halted ? " &middot; <b>halted</b>" : "") + "</p>";
    h += '<div class="controls">' + [[1, "Next step"], [10, "&times;10"], [100, "&times;100"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") +
      '<button type="button" data-end="1"' + (big || halted ? " disabled" : "") + ">To the end of this countdown</button>" +
      '<button type="button" data-reset="1">Start over</button></div>';
    if (big) h += '<p class="small">This countdown is too long to run: it takes ' + fmt(left) + " steps, and x would end with about " + fmt(left * 176n / 1000n) +
      " digits. Whether its reset halts depends on the last bits of that x, which nobody can compute. This is why the machine is called probviously halting: each reset halts with a fixed chance, but the next one is out of reach.</p>";
    h += '<div style="font:12px/1.5 ui-monospace,monospace;margin-top:8px;border-top:1px solid var(--line);padding-top:6px">' + log.slice(-6).map(function (x) { return "<div>" + x + "</div>"; }).join("") + "</div>";
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k); }; });
    box.querySelector("[data-end]").onclick = toEnd;
    box.querySelector("[data-reset]").onclick = reset;
  }
  reset();
})();
"""

HTML = [
    '<div class="col"><p>This panel runs the phase map in your browser from the configuration the machine reaches at',
    'step 388. In a phase, every step of the map multiplies x by 3/2 (plus 7) and counts c down by 2. When c reaches',
    '0 or 1 the machine resets: depending on the last bits of x it halts, or it starts a new countdown about as long as',
    'x is large. So each phase is much longer than the one before. Click through the first phases, then try to finish',
    'the third.</p></div>',
    '<div class="panel" id="cdw"></div>',
    '<div class="col"><p class="small">The panel computes <code>next</code> of <code>lean/Reset.lean</code>, which Lean proves',
    'the machine follows. <code>py/widget.py check</code> compares the panel\'s code with <code>next_map</code> in',
    '<code>py/model.py</code>.</p></div>',
]


def section():
    return {"id": SID, "eyebrow": "Try it", "heading": "The countdown, step by step",
            "html": HTML + ["<script>" + CORE + UI + "</script>"]}


def write():
    p = os.path.join(HERE, "..", "status.json")
    raw = open(p).read()
    d = json.loads(raw)
    ex = d["explainer"]
    secs = [s for s in ex.get("sections", []) if s["id"] != SID]
    k = next((i + 1 for i, s in enumerate(secs) if s["heading"].startswith("A countdown")), len(secs))
    secs.insert(k, section())
    ex["sections"] = secs
    ind = 1 if raw.startswith('{\n "') else 2
    open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
    print("section", SID, "written at position", k)


def check():
    js = CORE + r"""
var s = [4n, 4n, false], out = [];
while (s !== null && s[1] < 1000000n) { s = cdNext(s[0], s[1], s[2]); out.push(s === null ? "halt" : s[0] + " " + s[1] + " " + s[2]); }
console.log(out.join("\n"));
"""
    got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.strip().split("\n")
    st, i = (4, 4, False), 0
    while st is not None and st[1] < 10 ** 6:
        st = model.next_map(*st)
        want = "halt" if st is None else f"{st[0]} {st[1]} {'true' if st[2] else 'false'}"
        if got[i] != want:
            sys.exit(f"step {i + 1} differs: {got[i]} vs {want}")
        i += 1
    # random states too
    import random
    random.seed(1)
    cases = [(random.randrange(4, 10 ** 6), random.randrange(0, 5), random.random() < 0.5) for _ in range(20000)]
    js2 = CORE + r"""var C = JSON.parse(require("fs").readFileSync(0, "utf8"));
console.log(C.map(function (q) { var g = cdNext(BigInt(q[0]), BigInt(q[1]), q[2]); return g === null ? "halt" : g[0] + " " + g[1] + " " + g[2]; }).join("\n"));
"""
    got2 = subprocess.run(["node", "-e", js2], input=json.dumps([[str(x), str(c), b] for x, c, b in cases]),
                          capture_output=True, text=True, check=True).stdout.strip().split("\n")
    for (x, c, b), g in zip(cases, got2):
        st = model.next_map(x, c, b)
        want = "halt" if st is None else f"{st[0]} {st[1]} {'true' if st[2] else 'false'}"
        if g != want:
            sys.exit(f"state {(x, c, b)} differs")
    print(f"the page's map agrees with next_map on the orbit ({i} steps, until c has 7 digits) and on 20,000 random states")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 2 and sys.argv[1] == "check":
        check()
    else:
        sys.exit(__doc__)
