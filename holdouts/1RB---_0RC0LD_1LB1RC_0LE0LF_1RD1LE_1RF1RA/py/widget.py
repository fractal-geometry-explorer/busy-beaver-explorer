"""Interactive block map for the explainer of 1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA.

The panel runs the block map of lean/Blocks.lean (the same cases as nxt2 in blockmap.py) in the browser and draws the
two block lists around the head, frame by frame.

  python3 holdouts/1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA/py/widget.py write   put the section into status.json
  python3 holdouts/1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA/py/widget.py check N compare the page's map with nxt2 (node)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import blockmap  # noqa: E402

SID = "blockmap-live"

# The map itself: a frame is [state, L, R] with L, R arrays of BigInt (nearest the head first). Returns
# [frame, steps] or null at a critical frame. Same cases and order as nxt2 in blockmap.py.
CORE = r"""
function bmNext(f) {
  var q = f[0], L = f[1], R = f[2];
  function hd(X) { return X.length ? X[0] : 0n; }
  function tl(X) { return X.slice(1); }
  var i, m, r, a, b, s, L1, R1, L2, R2;
  if (q === "E") {
    i = hd(L); L1 = tl(L); m = hd(R); R1 = tl(R);
    if (m === 0n) return [["E", L1, [i + 1n].concat(R1)], i + 3n];
    if (m === 1n) { r = hd(R1); R2 = tl(R1); return [["C", [r, i + 2n].concat(L1), R2], r + 5n]; }
    return [["C", [m - 2n, i + 2n].concat(L1), R1], m + 7n];
  }
  if (q === "C") {
    a = hd(L); L1 = tl(L); r = hd(R); R1 = tl(R);
    if (a === 0n) return [["C", [r + 1n].concat(L1), R1], r + 3n];
    if (a === 1n) { b = hd(L1); L2 = tl(L1); return [["E", L2, [b, 0n, r + 1n].concat(R1)], b + 3n]; }
    if (a === 2n) { if (r >= 1n) return null; b = hd(L1); L2 = tl(L1); return [["B", [b + 5n].concat(L2), R1], 8n]; }
    return [["C", [r + 1n, a - 1n].concat(L1), R1], r + 7n];
  }
  if (q === "B") {
    a = hd(L); L1 = tl(L); r = hd(R); R1 = tl(R);
    if (r === 0n) { s = hd(R1); R2 = tl(R1); return [["C", [s, a].concat(L1), R2], s + 1n]; }
    if (a === 0n) { b = hd(L1); L2 = tl(L1); return [["E", L2, [b, 0n, r - 1n].concat(R1)], b + 2n]; }
    if (a === 1n) {
      b = hd(L1); L2 = tl(L1);
      if (r === 1n) return [["F", [b + 4n].concat(L2), R1], 6n];
      if (r === 2n) return [["B", [b + 5n].concat(L2), R1], 7n];
      return null;
    }
    return [["C", [r - 1n, a].concat(L1), R1], r + 4n];
  }
  a = hd(L); L1 = tl(L); r = hd(R); R1 = tl(R);
  if (r === 0n) return [["F", [a + 1n].concat(L1), R1], 1n];
  if (r === 1n) return [["B", [a + 2n].concat(L1), R1], 2n];
  return null;
}
"""

UI = r"""
(function () {
  var box = document.getElementById("bmw");
  var f, n, t, stop;
  function fmt(x) { return x.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ","); }
  function reset() { f = ["B", [1n], []]; n = 0n; t = 1n; stop = ""; draw(); }
  function go(k) {
    for (var j = 0; j < k && !stop; j++) {
      var g = bmNext(f);
      if (g === null) { stop = "critical frame: the machine halts here"; break; }
      f = g[0]; t += g[1]; n += 1n;
    }
    draw();
  }
  function bar(v, side) {
    var x = Number(v), h = 6 + 14 * Math.log2(1 + x);
    var small = x < 20;
    return '<div title="' + side + ' block of ' + fmt(v) + ' cells" style="display:flex;flex-direction:column;justify-content:flex-end;align-items:center;min-width:30px;margin:0 1px">' +
      '<div style="width:14px;height:' + h.toFixed(0) + 'px;border-radius:3px 3px 0 0;background:' + (small ? "var(--heur)" : "var(--fg2)") + '"></div>' +
      '<div style="font:11px/1.2 ui-monospace,monospace;color:var(--muted)">' + fmt(v) + "</div></div>";
  }
  function draw() {
    var q = f[0], L = f[1], R = f[2], i, h = "", ones = 0n;
    L.forEach(function (v) { ones += v; }); R.forEach(function (v) { ones += v; });
    h += '<div style="display:flex;align-items:flex-end;overflow-x:auto;padding:8px 0 4px;min-height:150px">';
    for (i = L.length - 1; i >= 0; i--) h += bar(L[i], "left");
    h += '<div style="display:flex;flex-direction:column;align-items:center;margin:0 6px"><div style="font-weight:700;color:var(--ink)">' + q + '</div>' +
      '<div style="width:2px;height:90px;background:var(--ink)"></div><div style="font:11px ui-monospace,monospace;color:var(--muted)">head</div></div>';
    for (i = 0; i < R.length; i++) h += bar(R[i], "right");
    h += "</div>";
    h += '<div class="small" style="margin:6px 0">Frame <b>' + fmt(n) + "</b> &middot; machine step <b>" + fmt(t) + "</b> &middot; " +
      fmt(BigInt(L.length + R.length)) + " blocks, " + fmt(ones) + " ones" + (stop ? " &middot; <b>" + stop + "</b>" : "") + "</div>";
    h += '<div class="controls">' + [[1, "Next frame"], [10, "&times;10"], [100, "&times;100"], [10000, "&times;10,000"], [1000000, "&times;1,000,000"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") +
      '<button type="button" data-reset="1">Start over</button></div>';
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k); }; });
    box.querySelector("[data-reset]").onclick = reset;
  }
  reset();
})();
"""

HTML = [
    '<div class="col"><p>This panel runs the block map in your browser, one frame per click. Each bar is a block of 1s',
    '(height grows with the logarithm of its length, the number below is the length), drawn in tape order with the head',
    'and its state in the middle. Blocks shorter than 20 cells are coloured: a halt needs two of them side by side, a block',
    'cut to exactly 3 cells next to a block of exactly 8. Watch the left end: a zigzag cuts the first block to about two',
    'thirds again and again, the cut cells move to its neighbour, and then the head sweeps right and every block moves.</p></div>',
    '<div class="panel" id="bmw"></div>',
    '<div class="col"><p class="small">The rules in the panel are the 16 cases of the block map, proved in Lean for every',
    'list of blocks (<code>next_sound</code>, <code>lean/Blocks.lean</code>); the frame count and step count follow the map,',
    'which <code>py/blockmap.py check</code> compares with the machine step by step, and <code>py/widget.py check</code>',
    'compares the panel\'s code with <code>py/blockmap.py</code>. It starts one step after blank tape.</p></div>',
]


def section():
    return {"id": SID, "eyebrow": "Try it", "heading": "The block map, frame by frame",
            "html": HTML + ["<script>" + CORE + UI + "</script>"]}


def write():
    p = os.path.join(HERE, "..", "status.json")
    raw = open(p).read()
    d = json.loads(raw)
    ex = d["explainer"]
    secs = [s for s in ex.get("sections", []) if s["id"] != SID]
    # after the section that defines the block map
    k = next((i + 1 for i, s in enumerate(secs) if "arithmetic on a list" in s["heading"]), len(secs))
    secs.insert(k, section())
    ex["sections"] = secs
    ind = 1 if raw.startswith('{\n "') else 2
    open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
    print("section", SID, "written at position", k)


def check(N):
    js = CORE + r"""
var f = ["B", [1n], []], out = [];
for (var k = 0; k < %d; k++) { var g = bmNext(f); if (g === null) { out.push("halt"); break; } f = g[0];
  out.push(f[0] + " " + f[1].join(",") + " " + f[2].join(",") + " " + g[1]); }
console.log(out.join("\n"));
""" % N
    got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.split("\n")
    f = blockmap.START
    for k in range(N):
        g = blockmap.nxt2(f)
        f = g[0]
        want = f"{f[0]} {','.join(map(str, f[1]))} {','.join(map(str, f[2]))} {g[1]}"
        if got[k] != want:
            sys.exit(f"frame {k + 1} differs:\n page {got[k]}\n py   {want}")
    print(f"the page's block map agrees with blockmap.py on the first {N} frames")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
