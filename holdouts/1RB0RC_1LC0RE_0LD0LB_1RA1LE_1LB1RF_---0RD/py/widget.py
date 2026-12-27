"""Interactive frames for the explainers of 1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD and its renamed twin
1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA.

The panel runs the token model of tokens.py in the browser: the rewriting rules on the frame L | R (lean/Tokens.lean
`next`), and at a reset, where no rule applies, the machine itself until the next frame. Both pages get the same
panel; each starts with its own machine and can switch to the other.

  python3 holdouts/1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD/py/widget.py write    put the section into both status.json
  python3 holdouts/1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD/py/widget.py check N  compare the page's code with tokens.py
                                                                                     for N frames of each machine (node)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tokens  # noqa: E402

SID = "frames-live"
PAGES = {False: ("1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD", "Eight rules on two words"),
         True: ("1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA", "A renamed twin")}

# Same code as tokens.py: tkStep is `step`, tkRaw is `raw_next`, tkNext one frame of `run`.
CORE = r"""
var TK_M = [["1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD", 3], ["1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA", 0]];
function tkTable(m) {
  var T = [];
  m.split("_").forEach(function (r, s) { for (var b = 0; b < 2; b++) { var c = r.substr(3 * b, 3);
    T[2 * s + b] = c[0] === "-" ? null : [+c[0], c[1] === "R" ? 1 : -1, c.charCodeAt(2) - 65]; } });
  return T;
}
function tkOnes(n) { var a = []; for (var i = 0; i < n; i++) a.push("1"); return a; }
function tkRep(w, n) { var a = []; for (var i = 0; i < n; i++) a.push.apply(a, w); return a; }
function tkChain(L) {
  var j = 0, i = L.length;
  while (i >= 2 && L[i - 1] === "X" && L[i - 2] === "1") { j++; i -= 2; }
  if (i >= 1 && L[i - 1] === "X" && (i === 1 || L[i - 2] === "0")) return [L.slice(0, Math.max(i - 2, 0)), j];
  return null;
}
function tkStep(L, R) {
  var n = R.length, d = 0, k, rest, c;
  while (d < n && R[d] === "1") d++;
  if (d === 0) {
    if (n === 0) return null;
    k = 0; while (k < L.length && L[L.length - 1 - k] === "1") k++;
    rest = L.slice(0, L.length - k);
    if (!rest.length || rest[rest.length - 1] === "0") return ["R1", rest.slice(0, -1), tkOnes(k + 2).concat(R.slice(1)), 4 * k + 10];
    c = tkChain(rest);
    if (c) return ["R4", c[0], ["0", "0"].concat(tkRep(["1", "0", "0"], c[1]), tkOnes(k + 2), R.slice(1)), 8 * c[1] + 4 * k + 14];
    return null;
  }
  if (d + 1 >= n) return null;
  if (R[d + 1] === "0") return ["R2", L.concat(["1"], tkRep(["0"], d - 1), ["X"]), R.slice(d + 2), d === 1 ? 8 : 10 * d - 2];
  if (d >= 2) return ["R3", L.concat(["1"], tkRep(["0"], d - 2)), ["0", "0", "0"].concat(R.slice(d + 2)), d === 2 ? 24 : 10 * d + 4];
  if (!L.length || L[L.length - 1] === "0") return ["R5a", L.slice(0, -1), ["1", "0", "0", "0"].concat(R.slice(3)), 18];
  c = tkChain(L);
  if (c) return ["R5", c[0], ["0", "0"].concat(tkRep(["1", "0", "0"], c[1]), ["1", "0", "0", "0"], R.slice(3)), 8 * c[1] + 22];
  return null;
}
function tkRaw(T, S, L, R) {
  var cells = [], i;
  L.forEach(function (t) { cells.push.apply(cells, t === "0" ? [0, 0] : t === "1" ? [1, 1] : [0, 1, 0, 1]); });
  var pos = cells.length; cells.push(0, 0);
  R.forEach(function (t) { cells.push.apply(cells, t === "1" ? [1, 1] : [1, 0]); });
  var tape = new Map(); cells.forEach(function (c, j) { if (c) tape.set(j, 1); });
  var g = function (j) { return tape.get(j) || 0; };
  var mn = 0, mx = cells.length - 1, st = S;
  for (var k = 0; k < 1e7; k++) {
    var t = T[2 * st + g(pos)];
    if (!t) return ["HALT", k + 1];
    if (t[0]) tape.set(pos, 1); else tape.delete(pos);
    pos += t[1]; st = t[2]; if (pos < mn) mn = pos; if (pos > mx) mx = pos;
    if (st === S && !g(pos) && !g(pos + 1)) {
      var R2 = [], L2 = [], ok = true;
      for (i = pos + 2; i <= mx; i += 2) { var a = g(i), b = g(i + 1); if (a && b) R2.push("1"); else if (a) R2.push("0"); else break; }
      for (var j = i; j <= mx; j++) if (g(j)) { ok = false; break; }
      if (ok) {
        for (i = pos - 1; i >= mn;) {
          var x = g(i - 1), y = g(i);
          if (x && y) { L2.push("1"); i -= 2; } else if (!x && !y) { L2.push("0"); i -= 2; }
          else if (!x && y && !g(i - 3) && g(i - 2)) { L2.push("X"); i -= 4; } else { ok = false; break; }
        }
      }
      if (ok) { L2.reverse(); while (L2.length && L2[0] === "0") L2.shift(); return [L2, R2, k + 1]; }
    }
  }
  throw new Error("no frame reached");
}
function tkStart(twin) { return {twin: twin, T: tkTable(TK_M[twin][0]), S: TK_M[twin][1], L: [], R: twin ? [] : ["0", "0"], steps: twin ? 0 : 5, frames: 0, halted: false, last: ""}; }
function tkNext(m) {
  var nx = tkStep(m.L, m.R);
  if (!nx) {
    var rn = tkRaw(m.T, m.S, m.L, m.R);
    if (rn[0] === "HALT") { m.halted = true; m.steps += rn[1]; return false; }
    nx = ["reset", rn[0], rn[1], rn[2]];
  }
  m.last = nx[0]; m.L = nx[1]; m.R = nx[2]; m.steps += nx[3]; m.frames++;
  while (m.L.length && m.L[0] === "0") m.L.shift();
  return true;
}
"""

UI = r"""
(function () {
  var box = document.getElementById("tkw"), m, busy = false, resets = [], twin = TWIN0;
  var NAMES = {R1: "R1", R2: "R2", R3: "R3", R4: "R4", R5: "R5", R5a: "R5a", reset: "a reset (no rule applies; the machine runs to the next frame)"};
  function word(w, isL) {
    var s = w.join("");
    if (!s) return '<span style="color:var(--muted)">empty</span>';
    if (s.length > 160) s = s.slice(0, 70) + " &hellip; " + s.slice(-70);
    return s.replace(/X/g, '<b style="color:var(--heur)">X</b>');
  }
  function reset() { m = tkStart(twin); resets = []; draw(); }
  function go(k, untilReset) {
    if (busy || m.halted) return;
    busy = true;
    var target = m.frames + k, t0 = Date.now();
    (function slice() {
      while (m.frames < target) {
        if (!tkNext(m)) break;
        if (m.last === "reset") { resets.push([m.frames, m.steps]); if (untilReset) break; }
        if (Date.now() - t0 > 40) { t0 = Date.now(); draw(true); setTimeout(slice, 0); return; }
      }
      busy = false; draw();
    })();
  }
  function draw(running) {
    var h = '<div class="controls" style="margin-bottom:8px">' + ["<code>1RB0RC_1LC0RE_&hellip;</code> (head in D)", "<code>1RB1LE_1RC0RD_&hellip;</code> (head in A)"].map(function (t, i) {
      return '<button type="button" data-twin="' + i + '"' + (i === twin ? ' style="border-color:var(--ink);font-weight:700"' : "") + ">" + t + "</button>"; }).join("") + "</div>";
    h += '<div style="font:14px/1.7 ui-monospace,monospace;word-break:break-all;padding:6px 0">L = ' + word(m.L) +
      '<br>R = ' + word(m.R) + "</div>";
    h += '<p class="small">Frame <b>' + m.frames.toLocaleString("en") + "</b> &middot; step <b>" + m.steps.toLocaleString("en") + "</b> &middot; L has " +
      m.L.length + " tokens, R has " + m.R.length + (m.last ? " &middot; last move: " + NAMES[m.last] : "") + (running ? " &middot; running&hellip;" : "") +
      (m.halted ? " &middot; <b>the machine halts</b>" : "") + "</p>";
    if (resets.length) h += '<p class="small">Resets so far (frame, step): ' + resets.slice(-6).map(function (r) {
      return r[0].toLocaleString("en") + " at " + r[1].toLocaleString("en"); }).join("; ") + (resets.length > 6 ? " (last 6 of " + resets.length + ")" : "") + "</p>";
    h += '<div class="controls">' + [[1, "Next frame"], [100, "&times;100"], [10000, "&times;10,000"], [1000000, "&times;1,000,000"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") +
      '<button type="button" data-r="1">To the next reset</button><button type="button" data-reset="1">Start over</button></div>';
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k, false); }; });
    box.querySelector("[data-r]").onclick = function () { go(1e9, true); };
    box.querySelector("[data-reset]").onclick = function () { if (!busy) reset(); };
    box.querySelectorAll("button[data-twin]").forEach(function (b) { b.onclick = function () { if (!busy) { twin = +b.dataset.twin; reset(); } }; });
  }
  reset();
})();
"""


def html(twin):
    me, other = PAGES[twin][0], PAGES[not twin][0]
    return [
        '<div class="col"><p>This panel runs the token model in your browser, from blank tape. A frame is the tape at a',
        'moment the head is on a pair <code>00</code> in state ' + ("A" if twin else "D") + ', read as two words: L left of the',
        'head (<code>11</code> = 1, <code>00</code> = 0, <code>0101</code> = X), R right of it (<code>11</code> = 1,',
        '<code>10</code> = 0). One click is one frame: one of the rewriting rules, or at a reset, where R is used up and no',
        'rule applies, the machine itself until the next frame. After a few early resets come the two that start the',
        'epochs, at frames 1,081,245 and 3,884,723 (steps 2.3&middot;10<sup>7</sup> and 8.2&middot;10<sup>7</sup>); the',
        '&ldquo;next reset&rdquo; button gets there in a second or two. The next one is not due until step',
        '3.2&middot;10<sup>12</sup>, out of reach here. The buttons at the top switch between this machine and its renamed twin',
        '<code>' + other + '</code>, so you can watch the two runs keep in step.</p></div>',
        '<div class="panel" id="tkw"></div>',
        '<div class="col"><p class="small">The rules are proved in Lean for words of any length (<code>lean/Rules.lean</code>,',
        '<code>lean/Tokens.lean</code> of <code>' + PAGES[False][0] + '</code>). <code>py/widget.py check</code> there compares',
        'the panel\'s code with <code>py/tokens.py</code> frame by frame, and <code>py/tokens.py check</code> compares the',
        'rules with the machine.</p></div>',
    ]


def section(twin):
    return {"id": SID, "eyebrow": "Try it", "heading": "The frames, one rule at a time",
            "html": html(twin) + ["<script>var TWIN0 = " + str(int(twin)) + ";" + CORE + UI + "</script>"]}


def write():
    for twin, (m, after) in PAGES.items():
        p = os.path.join(HERE, "..", "..", m, "status.json")
        raw = open(p).read()
        d = json.loads(raw)
        ex = d["explainer"]
        secs = [s for s in ex.get("sections", []) if s["id"] != SID]
        k = next((i + 1 for i, s in enumerate(secs) if s["heading"].startswith(after)), len(secs))
        secs.insert(k, section(twin))
        ex["sections"] = secs
        ind = 1 if raw.startswith('{\n "') else 2
        open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
        print(m, "section", SID, "written at position", k)


def check(N):
    for twin in (False, True):
        js = CORE + r"""
var m = tkStart(%d), out = [];
for (var j = 0; j < %d; j++) { if (!tkNext(m)) { out.push("HALT"); break; }
  if (j < 50000 || m.last === "reset" || j === %d - 1) out.push(j + " " + m.last + " " + m.L.join("") + " " + m.R.join("") + " " + m.steps); }
console.log(out.join("\n"));
""" % (int(twin), N, N)
        got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.split("\n")[:-1]
        m, S = tokens.MACHINES[twin]
        T = tokens.table(m)
        L, R, steps = ([], [], 0) if twin else ([], ["0", "0"], 5)
        want, nres = [], 0
        for j in range(N):
            nx = tokens.step(L, R)
            if nx is None:
                rn = tokens.raw_next(T, S, L, R)
                assert rn[0] != "HALT"
                nx = ("reset", rn[0], rn[1], rn[2])
                nres += 1
            L, R, steps = nx[1], nx[2], steps + nx[3]
            while L and L[0] == "0":
                L.pop(0)
            if j < 50000 or nx[0] == "reset" or j == N - 1:
                want.append(f"{j} {nx[0]} {''.join(L)} {''.join(R)} {steps}")
        if got != want:
            bad = next(i for i, (a, b) in enumerate(zip(got + [""], want + [""])) if a != b)
            sys.exit(f"{m}: line {bad} differs:\n page {got[bad][:200] if bad < len(got) else None}\n py   {want[bad][:200]}")
        print(f"{m}: the page's code agrees with tokens.py on every one of the first {min(N, 50000)} frames, at all {nres} resets,"
              f" and at frame {N} (step {steps:,})")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
