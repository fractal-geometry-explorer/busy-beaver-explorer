"""Interactive digit list for the explainer of 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD.

The panel runs `operation` of sizes.py (single moves of lean/StackMap.lean, with whole passages of the map on sizes of
lean/SizeMap.lean done at once) in the browser and draws the two lists of digits around the head.

  python3 holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/py/widget.py write    put the section into status.json
  python3 holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/py/widget.py check N  compare the page's code with sizes.py (node)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sizes  # noqa: E402

SID = "digits-live"

# A side is a stack of runs [value, copies] (BigInt), top = nearest the head = last. Same code as sizes.py.
CORE = r"""
function dPush(X, v, c) { if (c === undefined) c = 1n; if (c > 0n) { if (X.length && X[X.length - 1][0] === v) X[X.length - 1][1] += c; else X.push([v, c]); } }
function dPop(X) { var t = X[X.length - 1], v = t[0]; if (t[1] === 1n) X.pop(); else t[1] -= 1n; return v; }
function dBump(X, n) { if (n === undefined) n = 1n; dPush(X, X.length ? dPop(X) + n : n - 1n); }
function dSeat(X, c) { dBump(X); dPush(X, 1n, c - 1n); dPush(X, 0n); }
function dMove(mode, L, R) {
  var v;
  if (mode === "A") { dBump(L); return "R"; }
  if ((mode === "B" || mode === "R") && !R.length) { dBump(L); return "C"; }
  if (mode === "B") { v = dPop(R); dBump(L); dPush(L, 0n); if (v >= 2n) dPush(R, v - 2n); return v === 1n ? "B" : "R"; }
  if (mode === "R") {
    v = dPop(R);
    if (v === 0n) { dBump(L); return "E"; }
    dBump(L, 2n);
    if (v === 1n) return "C";
    dPush(L, 0n); if (v >= 4n) dPush(R, v - 4n); return v === 3n ? "B" : "R";
  }
  if (mode === "C") {
    dBump(R);
    if (!L.length) return "A";
    v = dPop(L);
    if (v === 0n) { dPush(L, L.length ? 0n : 2n); return "R"; }
    if (v === 1n) { dPush(R, 0n); return "C"; }
    if (v === 2n) dBump(L, 3n); else { dPush(L, v - 3n); dPush(L, 0n); }
    return "B";
  }
  if (!R.length) return null;
  v = dPop(R);
  if (v === 0n) { dBump(L, 2n); return "A"; }
  if (v === 1n) { dPush(L, L.length ? 1n : 3n); return "C"; }
  dPush(L, L.length ? 0n : 2n); dPush(R, v - 2n); return "B";
}
function dEq(a, b) { return a && b && a[0] === b[0] && a[1] === b[1]; }
function dPassage(L, R) {
  var nL = L.length, nR = R.length;
  if (nL < 3 || !nR || !dEq(L[nL - 1], [2n, 1n]) || L[nL - 2][0] !== 1n || R[nR - 1][0] !== 1n) return null;
  var x = L[nL - 2][1], b = R[nR - 1][1], k = b / 4n, r = b % 4n;
  if (k < x) {
    if (nR < 2 || !dEq(R[nR - 2], [2n, 1n]) || (r % 2n === 1n && (nR < 3 || R[nR - 3][0] !== 1n))) return null;
    R.splice(nR - 2, 2); L.splice(nL - 2, 2);
    if (r % 2n === 1n) dPop(R);
    dPush(L, 1n, x - k - 1n); dPush(L, r > 1n ? 2n : 5n); dPush(L, 1n, 5n * k + [0n, 2n, 3n, 5n][Number(r)]); dPush(L, 2n);
    return "stop" + r;
  }
  var m = L[nL - 3][0], copies = L[nL - 3][1], left = b - 4n * x - 2n * (m / 3n) - 6n;
  if (copies !== 1n || m % 3n !== 2n || left < 0n || nL < 4) return null;
  L.splice(nL - 3, 3); R.pop();
  dPush(L, 2n); dPush(R, 1n, left); dBump(R); dPush(R, 1n, 5n * x + m + 5n);
  return "pass";
}
function dOperation(mode, L, R) {
  var name, a, x, k;
  if (mode === "C") {
    name = dPassage(L, R);
    if (name) return ["C", name];
    if (L.length > 1 && L[L.length - 1][0] === 1n && dEq(L[L.length - 2], [2n, 1n])) {
      a = L.pop()[1];
      if (L.length > 1 && L[L.length - 2][0] === 1n) {
        x = L[L.length - 2][1];
        k = !R.length ? x : (R[R.length - 1][0] === 1n ? (x < R[R.length - 1][1] / 4n ? x : R[R.length - 1][1] / 4n) : 0n);
        if (k) {
          L.pop();
          if (L[L.length - 1][1] === k) L.pop(); else L[L.length - 1][1] -= k;
          dPush(L, 2n);
          if (!R.length) { dPush(L, 1n, a + 3n * k); return ["C", "walk"]; }
          if (R[R.length - 1][1] === 4n * k) R.pop(); else R[R.length - 1][1] -= 4n * k;
          dPush(L, 1n, a + 5n * k);
          return ["C", "eat"];
        }
      }
      dSeat(R, a);
      return ["C", "cross"];
    }
    if (L.length && L[L.length - 1][0] === 1n) { dSeat(R, L.pop()[1]); return ["C", "cross"]; }
  }
  if (mode === "B" && R.length && R[R.length - 1][0] === 1n) { dSeat(L, R.pop()[1]); return ["B", "cross"]; }
  return [dMove(mode, L, R), "move"];
}
"""

UI = r"""
(function () {
  var box = document.getElementById("dgw");
  var mode, L, R, n, last, counts, halted;
  var NAMES = {move: "single move", cross: "a 1 crosses a block", walk: "a marker walks", eat: "a marker eats",
               pass: "passage: the marker gets through", stop0: "passage: the block is used up", stop1: "passage: the block is used up",
               stop2: "passage: the block is used up", stop3: "passage: the block is used up"};
  function fmt(x) { var s = x.toString(); return s.length > 12 ? s.slice(0, 4) + "&hellip;(" + s.length + " digits)" : s.replace(/\B(?=(\d{3})+(?!\d))/g, ","); }
  function reset() { mode = "E"; L = []; R = [[0n, 1n]]; n = 0; last = ""; counts = {}; halted = false; draw(); }
  function go(k) {
    for (var j = 0; j < k && !halted; j++) {
      var r = dOperation(mode, L, R); n++; last = r[1]; counts[r[1]] = (counts[r[1]] || 0) + 1;
      if (r[0] === null) { halted = true; break; }
      mode = r[0];
    }
    draw();
  }
  function chip(run) {
    var d = run[0] + 1n, c = run[1], mark = d !== 2n;
    return '<span style="display:inline-block;margin:2px;padding:2px 6px;border-radius:5px;font:13px ui-monospace,monospace;' +
      (mark ? "background:var(--heur-bg);color:var(--heur);font-weight:700" : "background:var(--sunk);color:var(--fg)") + '">' +
      d + (c > 1n ? "<sup>" + fmt(c) + "</sup>" : "") + "</span>";
  }
  function draw() {
    var h = '<div style="line-height:2;padding:6px 0;word-break:break-all">', i;
    for (i = 0; i < L.length; i++) h += chip(L[i]);
    h += '<span style="display:inline-block;margin:2px 6px;padding:2px 6px;border-radius:5px;background:var(--ink);color:var(--surface);font:700 13px ui-monospace,monospace">' + (halted ? "HALT" : mode) + "</span>";
    for (i = R.length - 1; i >= 0; i--) h += chip(R[i]);
    h += "</div>";
    var tot = 0; for (var k in counts) tot += counts[k];
    h += '<p class="small">Operation <b>' + n.toLocaleString("en") + "</b>" + (last ? " &middot; last: " + NAMES[last] : "") +
      " &middot; passages so far: " + ((counts.pass || 0) + (counts.stop0 || 0) + (counts.stop1 || 0) + (counts.stop2 || 0) + (counts.stop3 || 0)) +
      (halted ? " &middot; <b>the machine halts</b>" : "") + "</p>";
    h += '<div class="controls">' + [[1, "Next operation"], [10, "&times;10"], [1000, "&times;1,000"], [100000, "&times;100,000"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") + '<button type="button" data-reset="1">Start over</button></div>';
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k); }; });
    box.querySelector("[data-reset]").onclick = reset;
  }
  reset();
})();
"""

HTML = [
    '<div class="col"><p>This panel runs the machine in your browser as the map on its two lists of digits, from blank',
    'tape. Each chip is a digit, the length of a run of 1s; a small raised number counts equal digits in a row, so',
    '2<sup>30</sup> is thirty 2s. Markers (every digit other than 2) are coloured, and the dark chip is the head with its',
    'mode. One click is one operation: a single move of the map, a 1 crossing a whole block of 2s, a marker walking',
    'or eating its way through a block, or a whole passage of the map on sizes. Watch markers crawl right through the',
    '2s and merge, and every so often the long block at the left end being cut up and rebuilt.</p></div>',
    '<div class="panel" id="dgw"></div>',
    '<div class="col"><p class="small">The single moves are the map of <code>lean/StackMap.lean</code>, which Lean proves',
    'the machine follows (it halts iff the orbit stops); the passages are the map on sizes of <code>lean/SizeMap.lean</code>,',
    'proved for all sizes. <code>py/sizes.py check</code> compares the operations with single moves, and',
    '<code>py/widget.py check</code> compares the panel\'s code with <code>py/sizes.py</code>.</p></div>',
]


def section():
    return {"id": SID, "eyebrow": "Try it", "heading": "The digits, operation by operation",
            "html": HTML + ["<script>" + CORE + UI + "</script>"]}


def write():
    p = os.path.join(HERE, "..", "status.json")
    raw = open(p).read()
    d = json.loads(raw)
    ex = d["explainer"]
    secs = [s for s in ex.get("sections", []) if s["id"] != SID]
    k = next((i + 1 for i, s in enumerate(secs) if s["heading"].startswith("A list of digits")), len(secs))
    secs.insert(k, section())
    ex["sections"] = secs
    ind = 1 if raw.startswith('{\n "') else 2
    open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
    print("section", SID, "written at position", k)


def show(mode, L, R):
    f = lambda X: ";".join(f"{v}x{c}" for v, c in X)
    return f"{mode} {f(L)} | {f(R)}"


def check(N):
    js = CORE + r"""
var mode = "E", L = [], R = [[0n, 1n]], out = [];
function f(X) { return X.map(function (r) { return r[0] + "x" + r[1]; }).join(";"); }
for (var j = 0; j < %d; j++) { var r = dOperation(mode, L, R); mode = r[0];
  if (j < 20000 || j === %d - 1 || mode === null) out.push(mode + " " + f(L) + " | " + f(R) + " " + r[1]); if (mode === null) break; }
console.log(out.join("\n"));
""" % (N, N)
    got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.split("\n")
    mode, L, R = "E", [], [[0, 1]]
    names = {}
    for j in range(N):
        mode, name = sizes.operation(mode, L, R)
        names[name] = names.get(name, 0) + 1
        line = got[j] if j < 20000 else (got[20000] if j == N - 1 else None)
        if line is not None and line != show(mode, L, R) + " " + name:
            sys.exit(f"operation {j + 1} differs:\n page {got[j][:200]}\n py   {(show(mode, L, R) + ' ' + name)[:200]}")
        if mode is None:
            break
    print(f"the page's code agrees with sizes.py on every one of the first {min(N, 20000)} operations from blank tape and on the state after {N}; cases: {names}")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
