"""Interactive tape of blocks and walls for the explainer of 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD.

The panel runs the machine cell by cell in the browser and, at each visit to the growing end (a new cell in state A),
draws the tape as long runs of p = 0111110 and the walls between them, as in "Blocks and digits".

  python3 holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/py/widget.py write    put the section into status.json
  python3 holdouts/1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/py/widget.py check N  compare the page's code with a plain
                                                                                       Python run for N visits (node)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
M = "1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD"
SID = "walls-live"

# The tape grows to the left. wlRun goes on to the next visit to the growing end and returns false at a halt.
# wlTape writes the tape mirrored, so the growing end is on the right next to the head; read that way it has exactly the
# form of the partner machine's records: left end, runs of 0101111 and the ten walls, then the end next to the head.
CORE = r"""
var WL_M = "1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD";
var wlW = [], wlD = [], wlN = [];
WL_M.split("_").forEach(function (r, s) {
  for (var b = 0; b < 2; b++) { var c = r.substr(3 * b, 3), i = 2 * s + b;
    if (c[2] === "-") { wlW[i] = 0; wlD[i] = 0; wlN[i] = -1; } else { wlW[i] = +c[0]; wlD[i] = c[1] === "R" ? 1 : -1; wlN[i] = c.charCodeAt(2) - 65; } }
});
function wlNew() { var n = 1 << 12; return {t: new Uint8Array(n), p: n - 8, lo: n - 8, hi: n - 8, s: 0, steps: 0, visits: 0, halted: false}; }
function wlGrow(m) {
  var n = m.t.length, add = n, t = new Uint8Array(n + add); t.set(m.t, add);
  m.t = t; m.p += add; m.lo += add; m.hi += add;
}
function wlRun(m) {
  var t = m.t, p = m.p, s = m.s, lo = m.lo, hi = m.hi, steps = m.steps, i;
  for (;;) {
    if (p < 2) { m.p = p; m.s = s; m.lo = lo; m.hi = hi; m.steps = steps; wlGrow(m); t = m.t; p = m.p; lo = m.lo; hi = m.hi; }
    if (p >= t.length - 2) { var t2 = new Uint8Array(t.length * 2); t2.set(t); m.t = t = t2; }
    i = 2 * s + t[p];
    if (wlN[i] < 0) { m.p = p; m.s = s; m.lo = lo; m.hi = hi; m.steps = steps; m.halted = true; return false; }
    t[p] = wlW[i]; p += wlD[i]; s = wlN[i]; steps++;
    if (p > hi) hi = p;
    if (p < lo) { lo = p; if (s === 0) { m.p = p; m.s = s; m.lo = lo; m.hi = hi; m.steps = steps; m.visits++; return true; } }
  }
}
function wlTape(m) { var a = []; for (var j = m.hi; j > m.p; j--) a.push(m.t[j]); return a.join(""); }
"""

UI = r"""
(function () {
  var box = document.getElementById("wlw"), m, busy = false;
  var P = "0101111", WALLS = ["01011", "01111", "0101101", "11", "01", "1111", "0101", "011111", "1", "011"];
  function rl(s) {
    // run-length form of a short literal, e.g. 0 1^9 0
    var out = [], i = 0;
    while (i < s.length) { var j = i; while (j < s.length && s[j] === s[i]) j++; out.push(j - i > 1 ? s[i] + "<sup>" + (j - i) + "</sup>" : s[i]); i = j; }
    return out.join(" ");
  }
  function parts(s) {
    var out = [], lit = "", i = 0;
    while (i < s.length) {
      var k = i; while (s.startsWith(P, k)) k += 7;
      var n = (k - i) / 7;
      if (n >= 2) { out.push(["w", lit]); lit = ""; out.push(["p", n]); i = k; }
      else { lit += s[i]; i++; }
    }
    out.push(["w", lit]);
    if (out.length > 1) { out[0][0] = "end"; out[out.length - 1][0] = "end"; }
    return out;
  }
  var CH = "display:inline-block;margin:2px;padding:2px 6px;border-radius:5px;font:13px ui-monospace,monospace;";
  function chip(x) {
    if (x[0] === "p") return '<span style="' + CH + 'background:var(--sunk);color:var(--muted)">' + x[1].toLocaleString("en") + "</span>";
    if (x[0] === "end") return x[1] ? '<span style="' + CH + 'border:1px dashed var(--line-strong);color:var(--muted)">' + rl(x[1]) + "</span>" : "";
    var d = WALLS.indexOf(x[1]);
    if (d < 0) return '<span title="not one of the ten walls" style="' + CH + 'background:var(--heur-bg);color:var(--heur);font-weight:700">' + rl(x[1]) + "</span>";
    var pass = d === 0 || d === 3 || d === 5;
    return '<span title="wall ' + d + ': ' + x[1] + '" style="' + CH + "font-weight:700;" +
      (pass ? "background:var(--kernel-bg);color:var(--ink)" : "background:var(--ink);color:var(--surface)") + '">' + d + "</span>";
  }
  function reset() { m = wlNew(); draw(); }
  function go(k) {
    if (busy || m.halted) return;
    busy = true;
    var target = m.visits + k, t0 = Date.now();
    (function slice() {
      while (m.visits < target && wlRun(m)) { if (Date.now() - t0 > 40) { t0 = Date.now(); draw(true); setTimeout(slice, 0); return; } }
      busy = false; draw();
    })();
  }
  function draw(running) {
    var ps = parts(wlTape(m)), walls = ps.filter(function (x) { return x[0] === "w"; }).length;
    var odd = ps.filter(function (x) { return x[0] === "w" && WALLS.indexOf(x[1]) < 0; }).length;
    var h = '<div style="line-height:2;padding:6px 0;word-break:break-all">' + ps.map(chip).join("") +
      '<span style="display:inline-block;margin:2px 6px;padding:2px 6px;border-radius:5px;background:var(--ink);color:var(--surface);font:700 13px ui-monospace,monospace">' +
      (m.halted ? "HALT" : String.fromCharCode(65 + m.s)) + "&gt;</span></div>";
    h += '<p class="small">Visit <b>' + m.visits.toLocaleString("en") + "</b> to the growing end &middot; step <b>" + m.steps.toLocaleString("en") +
      "</b> &middot; " + walls + " walls" + (odd ? " (" + odd + " not yet one of the ten)" : "") + (running ? " &middot; running&hellip;" : "") + (m.halted ? " &middot; <b>the machine halts</b>" : "") + "</p>";
    h += '<div class="controls">' + [[1, "Next visit"], [10, "&times;10"], [100, "&times;100"], [1000, "&times;1,000"], [10000, "&times;10,000"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") + '<button type="button" data-reset="1">Start over</button></div>';
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k); }; });
    box.querySelector("[data-reset]").onclick = function () { if (!busy) reset(); };
  }
  reset();
})();
"""

HTML = [
    '<div class="col"><p>This panel runs the machine in your browser, cell by cell from blank tape, and stops at each visit',
    'to the growing end (the head on a new cell in state A). The tape is drawn mirrored, with the growing end on the right,',
    'and then has the same form as a record of the partner machine: grey numbers count copies of the block',
    '<code>0101111</code>, and between them stand the walls, shown by their digit in the partner\'s table (hover for the',
    'cells). Light walls (digits 0, 3, 5) let a sweep through; dark walls turn it. Each sweep moves every wall it reaches',
    'to the next digit, so watch the digits tick over and the walls near the right end change most often. Dashed chips are',
    'the two ends of the tape, and a coloured chip is a stretch that is not one of the ten walls, which happens only for a',
    'short while around a birth or a merge (and in the first few hundred visits). Visit 22,157 is at step 399,962,650; the browser gets there in a few seconds.</p></div>',
    '<div class="panel" id="wlw"></div>',
    '<div class="col"><p class="small">The panel uses only the machine\'s table. <code>py/widget.py check</code> compares',
    'the step count of every visit, and the tape at the last one, with a plain Python run.</p></div>',
]


def section():
    return {"id": SID, "eyebrow": "Try it", "heading": "The walls, visit by visit",
            "html": HTML + ["<script>" + CORE + UI + "</script>"]}


def write():
    p = os.path.join(HERE, "..", "status.json")
    raw = open(p).read()
    d = json.loads(raw)
    ex = d["explainer"]
    secs = [s for s in ex.get("sections", []) if s["id"] != SID]
    k = next((i + 1 for i, s in enumerate(secs) if s["heading"].startswith("How the list changes")), len(secs))
    secs.insert(k, section())
    ex["sections"] = secs
    ind = 1 if raw.startswith('{\n "') else 2
    open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
    print("section", SID, "written at position", k)


def check(N):
    js = CORE + "var m = wlNew(), out = []; for (var j = 0; j < %d && wlRun(m); j++) out.push(m.steps); out.push(wlTape(m)); console.log(out.join('\\n'));" % N
    got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.split("\n")
    rows = [r[i:i + 3] for r in M.split("_") for i in (0, 3)]
    tape, p, s, lo, steps, visits = {}, 0, 0, 0, 0, 0
    while visits < N:
        r = rows[2 * s + tape.get(p, 0)]
        assert r[2] != "-", "halt"
        tape[p] = int(r[0]); p += 1 if r[1] == "R" else -1; s = ord(r[2]) - 65; steps += 1
        if p < lo:
            lo = p
            if s == 0:
                if int(got[visits]) != steps:
                    sys.exit(f"visit {visits + 1}: page step {got[visits]}, Python step {steps}")
                visits += 1
    hi = max(tape)
    want = "".join(str(tape.get(j, 0)) for j in range(hi, p, -1))
    if got[N] != want:
        sys.exit("tape at the last visit differs")
    print(f"the page's code agrees with a plain Python run at all {N} visits (step {steps:,}); tape of {len(want)} cells matches")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
