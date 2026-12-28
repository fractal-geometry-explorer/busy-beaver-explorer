"""The word-and-stack map of the twins on their explainers, with a panel that runs it.

The map is `next` of tools/lean/TM/Multiplier.lean (without the jump `vis`): the head is either reading the word on
its right (state B; for 2a also state D after the word 1011) or visiting the stack on its left (state C). `next_sound`
proves every rule for both twins, so the map is the glue between the three counters of the pages.

  python3 holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/py/widget.py write     both explainers: the section on the
                                                                                     map and the panel
  python3 holdouts/1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/py/widget.py check N   for both twins: the map against the
                                                                                     machine for N rules, and the page's
                                                                                     code against the map (node)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TWINS = {True: "1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---", False: "1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---"}
SID = "stackmap-live"
TOK = {"z": [0, 0, 1, 0], "o": [1, 0, 1, 0], "d": [1, 1, 0], "q": [0, 1, 0]}   # cells left of the head, nearest first


def step(mode, l, w, tw):
    """One rule of `next`: l the stack, top first; w the word. (mode, l, w, steps, name) or None."""
    w = w + [0] * (6 - len(w))
    if mode == "rd":
        if w[0] == 0:
            return "vt", l, [1, 0, 1] + w[1:], 5, "r0"
        if w[:2] == [1, 1]:
            return "vt", l, [1, 0, 0, 0] + w[2:], 7, "r11"
        if w[:3] == [1, 0, 0]:
            return "rd", ["d"] + l, w[3:], 7, "r100"
        if w[:4] == [1, 0, 1, 0]:
            return "rd", ["z"] + l, w[4:], 4, "r1010"
        if w[:4] == [1, 0, 1, 1]:
            if tw:
                return "alt", ["z"] + l, w[4:], 4, "r1011"
            if w[4] == 0:
                return "rd", ["o"] + l, w[4:], 12, "r1011"
        return None
    if mode == "alt":
        if w[:2] == [0, 0]:
            return "rd", l, w, 2, "a00"
        if w[:3] == [0, 1, 0]:
            return "rd", ["q"] + l, w[3:], 3, "a010"
        if w[:3] == [0, 1, 1]:
            return "alt", ["q"] + l, w[3:], 3, "a011"
        return None
    if not l:
        return "rd", l, w, 7, "end"
    t, r = l[0], l[1:]
    if t == "d":
        return "vt", r, [0, 0, 0] + w, 3, "d"
    if t == "z" and w[:2] in ([1, 0], [0, 0]):
        return "rd", ["o"] + r, w[2:], 3 if w[0] else 9, "z"
    if t == "o" and w[:2] == [1, 0]:
        return "vt", r, [1, 0, 1, 0, 1, 0] + w[2:], 8, "o1"
    if t == "o" and w[0] == 0:
        return "rd", r, [0, 0, 0] + w[1:], 3, "o0"
    if t == "q" and w[:2] in ([1, 0], [0, 0]):
        return "rd", ["d"] + r, w[2:], 3 if w[0] else 9, "q"
    if t == "q" and w[:2] == [0, 1]:
        return "rd", r, [1, 0, 1] + w[2:], 2, "q01"
    return None


def trim(w):
    w = list(w)
    while w and w[-1] == 0:
        w.pop()
    return w


START = ("rd", [], [0, 0, 0, 1, 0, 1], 31)   # both twins: blank tape reaches B> 0001 01 with stack [] at step 31


def machine_check(tw, N):
    """Run the map and the machine side by side; compare the whole tape after every rule."""
    rows = [r[i:i + 3] for r in TWINS[tw].split("_") for i in (0, 3)]
    t, p, s, n = {}, 0, 0, 0

    def run(k):
        nonlocal p, s, n
        for _ in range(k):
            r = rows[2 * s + t.get(p, 0)]
            assert r[2] != "-", "the machine halts"
            t[p] = int(r[0])
            p += 1 if r[1] == "R" else -1
            s = ord(r[2]) - 65
            n += 1

    mode, l, w, n0 = START
    run(n0)
    names = {}
    for it in range(N + 1):
        left = [c for x in l for c in TOK[x]] + [1]
        if mode == "vt":
            left, right, state = left[1:], [left[0]] + w, 2
        else:
            left, right, state = [1, 0] + left, w, 1 if mode == "rd" else 3
        assert s == state, (it, mode, s)
        lo, hi = min(t), max(t)
        got_l = trim([t.get(p - 1 - j, 0) for j in range(p - lo)])
        got_r = trim([t.get(p + j, 0) for j in range(hi - p + 1)])
        assert (got_l, got_r) == (trim(left), trim(right)), (it, mode, l[:6], w[:12])
        if it == N:
            break
        x = step(mode, l, w, tw)
        assert x, (it, mode, l[:6], w[:12])
        mode, l, w, k, name = x
        names[name] = names.get(name, 0) + 1
        run(k)
    return n, names


CORE = r"""
// The map: the stack S (array, top last), the word W (array, first cell last), the mode.
function smPush(W, a) { for (var i = a.length - 1; i >= 0; i--) W.push(a[i]); }
function smAt(W, i) { var j = W.length - 1 - i; return j >= 0 ? W[j] : 0; }
function smDrop(W, k) { for (var i = 0; i < k; i++) if (W.length) W.pop(); }
function smTrim(W) { var i = 0; while (i < W.length && W[i] === 0) i++; if (i) W.splice(0, i); }
function smStep(m) {
  var W = m.W, S = m.S, a = smAt(W, 0), b = smAt(W, 1), c = smAt(W, 2), d = smAt(W, 3), t;
  if (m.mode === "rd") {
    if (a === 0) { smDrop(W, 1); smPush(W, [1, 0, 1]); m.mode = "vt"; return [5, "r0"]; }
    if (b === 1) { smDrop(W, 2); smPush(W, [1, 0, 0, 0]); m.mode = "vt"; return [7, "r11"]; }
    if (c === 0) { smDrop(W, 3); S.push("d"); return [7, "r100"]; }
    if (d === 0) { smDrop(W, 4); S.push("z"); return [4, "r1010"]; }
    if (m.tw) { smDrop(W, 4); S.push("z"); m.mode = "alt"; return [4, "r1011"]; }
    if (smAt(W, 4) === 0) { smDrop(W, 4); S.push("o"); return [12, "r1011"]; }
    return null;
  }
  if (m.mode === "alt") {
    if (a === 0 && b === 0) { m.mode = "rd"; return [2, "a00"]; }
    if (a === 0 && b === 1 && c === 0) { smDrop(W, 3); S.push("q"); m.mode = "rd"; return [3, "a010"]; }
    if (a === 0 && b === 1 && c === 1) { smDrop(W, 3); S.push("q"); return [3, "a011"]; }
    return null;
  }
  if (!S.length) { m.mode = "rd"; return [7, "end"]; }
  t = S[S.length - 1];
  if (t === "d") { S.pop(); smPush(W, [0, 0, 0]); return [3, "d"]; }
  if (t === "z" && b === 0) { S[S.length - 1] = "o"; smDrop(W, 2); m.mode = "rd"; return [a ? 3 : 9, "z"]; }
  if (t === "o" && a === 1 && b === 0) { S.pop(); smDrop(W, 2); smPush(W, [1, 0, 1, 0, 1, 0]); return [8, "o1"]; }
  if (t === "o" && a === 0) { S.pop(); smDrop(W, 1); smPush(W, [0, 0, 0]); m.mode = "rd"; return [3, "o0"]; }
  if (t === "q" && b === 0) { S[S.length - 1] = "d"; smDrop(W, 2); m.mode = "rd"; return [a ? 3 : 9, "q"]; }
  if (t === "q" && a === 0 && b === 1) { S.pop(); smDrop(W, 2); smPush(W, [1, 0, 1]); m.mode = "rd"; return [2, "q01"]; }
  return null;
}
function smStart(tw) { var m = {tw: tw, mode: "rd", S: [], W: [], steps: 31, rules: 0, empties: 0, e011: 0, stuck: false}; smPush(m.W, [0, 0, 0, 1, 0, 1]); return m; }
function smNext(m) {
  var r = smStep(m);
  if (!r) { m.stuck = true; return null; }
  m.steps += r[0]; m.rules++;
  if (r[1] === "end") { m.empties++; if (smAt(m.W, 0) === 0 && smAt(m.W, 1) === 1 && smAt(m.W, 2) === 1) m.e011++; }
  if (m.W.length > 64 && m.W[0] === 0) smTrim(m.W);
  return r[1];
}
"""

UI = r"""
(function () {
  var box = document.getElementById("smw"), m, busy = false, tw = TW0, last = "";
  var NAMES = {r0: "B reads 0: a visit starts", r11: "B reads 11: a visit starts", r100: "B reads 100: pushes d", r1010: "B reads 1010: pushes z",
    r1011: "B reads 1011 (where the twins differ)", a00: "D reads 00", a010: "D reads 010: pushes q", a011: "D reads 011: pushes q",
    end: "the visit empties the stack", d: "the visit passes a d", z: "the visit ends at a 0 digit", o1: "the visit carries over a 1 digit",
    o0: "the visit ends at a 1 digit", q: "the visit ends at a q", q01: "the visit ends at a q"};
  var CH = "display:inline-block;margin:1px;padding:1px 5px;border-radius:4px;font:13px ui-monospace,monospace;";
  function stack() {
    var h = "", run = "", S = m.S;
    function flush() { if (run) { h += '<span style="' + CH + 'background:var(--sunk);color:var(--fg)">' + run + "</span>"; run = ""; } }
    for (var i = 0; i < S.length; i++) {
      if (S[i] === "z" || S[i] === "o") run += S[i] === "o" ? "1" : "0";
      else { flush(); h += '<span style="' + CH + "font-weight:700;" + (S[i] === "d" ? "background:var(--ink);color:var(--surface)" : "background:var(--heur-bg);color:var(--heur)") + '">' + S[i] + "</span>"; }
    }
    flush();
    return h || '<span style="color:var(--muted)">empty</span>';
  }
  function word() { var s = ""; for (var i = m.W.length - 1; i >= 0; i--) s += m.W[i]; s = s.replace(/0+$/, ""); return s.length > 120 ? s.slice(0, 120) + "&hellip;" : (s || "blank"); }
  function reset() { m = smStart(tw); last = ""; draw(); }
  function go(k, untilEmpty) {
    if (busy || m.stuck) return;
    busy = true;
    var target = m.rules + k, t0 = Date.now(), e0 = m.empties;
    (function slice() {
      while (m.rules < target) {
        var r = smNext(m); if (!r) break; last = r;
        if (untilEmpty && m.empties > e0) break;
        if (Date.now() - t0 > 40) { t0 = Date.now(); draw(true); setTimeout(slice, 0); return; }
      }
      busy = false; draw();
    })();
  }
  function draw(running) {
    var head = m.mode === "vt" ? "C" : m.mode === "alt" ? "D" : "B";
    var h = '<div class="controls" style="margin-bottom:8px">' + ["<code>1RB1RF_1LC0RD_&hellip;</code> (2b)", "<code>1RB1RD_1LC0RD_&hellip;</code> (2a)"].map(function (t, i) {
      return '<button type="button" data-tw="' + i + '"' + (i === (tw ? 1 : 0) ? ' style="border-color:var(--ink);font-weight:700"' : "") + ">" + t + "</button>"; }).join("") + "</div>";
    h += '<div style="line-height:1.9;word-break:break-all;padding:4px 0">' + stack() +
      '<span style="' + CH + 'margin:1px 6px;background:var(--ink);color:var(--surface);font-weight:700">' + head + (m.mode === "vt" ? "&lt;" : "&gt;") + "</span>" +
      '<span style="font:13px ui-monospace,monospace">' + word() + "</span></div>";
    h += '<p class="small">Rule <b>' + m.rules.toLocaleString("en") + "</b> &middot; step <b>" + m.steps.toLocaleString("en") + "</b> &middot; stack of " + m.S.length +
      " tokens &middot; visits that emptied the stack: " + m.empties + ", on a word starting <code>011</code>: <b>" + m.e011 + "</b>" +
      (last ? " &middot; last: " + NAMES[last] : "") + (running ? " &middot; running&hellip;" : "") + (m.stuck ? " &middot; <b>no rule applies</b>" : "") + "</p>";
    h += '<div class="controls">' + [[1, "Next rule"], [100, "&times;100"], [10000, "&times;10,000"], [1000000, "&times;1,000,000"]].map(function (b) {
      return '<button type="button" data-k="' + b[0] + '">' + b[1] + "</button>"; }).join("") +
      '<button type="button" data-e="1">To the next empty stack</button><button type="button" data-reset="1">Start over</button></div>';
    box.innerHTML = h;
    box.querySelectorAll("button[data-k]").forEach(function (b) { b.onclick = function () { go(+b.dataset.k, false); }; });
    box.querySelector("[data-e]").onclick = function () { go(1e9, true); };
    box.querySelector("[data-reset]").onclick = function () { if (!busy) reset(); };
    box.querySelectorAll("button[data-tw]").forEach(function (b) { b.onclick = function () { if (!busy) { tw = b.dataset.tw === "1"; reset(); } }; });
  }
  reset();
})();
"""

OPEN = [
    "<p>The three counters are parts of one state, and one map takes it from step to step. Following Google DeepMind's",
    "reduction (google-deepmind/cryptids), split the tape at the head: on the left a <b>stack</b> of tokens, nearest the",
    "head on top, <code>z</code> = <code>0100</code> and <code>o</code> = <code>0101</code> (a binary digit 0 or 1),",
    "<code>d</code> = <code>011</code> and <code>q</code> = <code>010</code>; on the right a <b>word</b> of cells. The",
    "head either reads the word (state B) or <b>visits</b> the stack (state C). Reading <code>100</code> or",
    "<code>1010</code> pushes a <code>d</code> or a <code>z</code>; reading <code>0</code> or <code>11</code> starts a",
    "visit. As a rule a visit adds one to the top block of digits: it turns a 0 digit into a 1 and ends, or carries over a",
    "1 digit into the one below; it passes a <code>d</code>, writing <code>000</code> into the word; and a visit that runs",
    "off the bottom of the stack ends there. The word <code>1011</code> is where the twins differ: 2b pushes an <code>o</code>, 2a",
    "goes to state D, which pushes <code>q</code> tokens. Every rule, with its exact step count, is proved in Lean for any",
    "stack and any word, for both twins (<code>next</code> and <code>next_sound</code> in",
    "<code>tools/lean/TM/Multiplier.lean</code>), and the map agrees with the machine at every rule from blank tape",
    "(<code>py/widget.py check</code>).</p>",
    "<p>In these terms the left counter is the lowest block of digits, above a fixed bottom <code>o d o d</code> (for 2a",
    "each of the 9,016 values the decoded counter takes up to step 3&middot;10<sup>7</sup> is also a value of the block),",
    "the <code>d</code> above it is the <code>11</code> that ends it, the middle counter is the next",
    "block up, and the tail is the far end of the word. The <code>d</code> between two blocks is the link: Lean proves that m tokens <code>d</code> above a 0 digit stay as they",
    "are and turn one visit into 2, 7, 24, 82, &hellip; visits to what is below (<code>block</code>). So the glue between",
    "the counters is not missing; it is this map, and Lean runs it with these jumps to 10<sup>1000</sup> steps without a",
    "halt.</p>",
    "<p>What is missing is a reason the map never stops. No rule applies, and the machine may halt, only after a visit",
    "that empties the whole stack while the word begins <code>011</code> (<code>not_halts_of_visits</code>). In the run",
    "that has not happened: the word began <code>011</code> about once per factor of ten in the step count, and each time",
    "the stack had room for far more visits than it got. From some other stacks the machine does halt (Lean has one that",
    "halts after 1,392 steps), so a proof has to use which stacks the run builds.</p>",
]

PANEL = [
    '<div class="col"><p>This panel runs the map in your browser from blank tape, one rule per click. The stack is drawn',
    'as on the tape, bottom on the left: grey chips are blocks of digits (1 for <code>o</code>, 0 for <code>z</code>,',
    'most significant first), dark chips are <code>d</code>, coloured ones <code>q</code>. The head chip shows B',
    'reading the word on its right, or C visiting the stack on its left. The counter at the bottom counts the visits that',
    'emptied the stack and how many of them came on a word starting <code>011</code>, the only place a halt could',
    'start. A million rules are about five million steps; the buttons at the top switch twins.</p></div>',
    '<div class="panel" id="smw"></div>',
]


def sections(tw):
    return [
        {"id": "open", "eyebrow": "The map", "heading": "One proved map for the whole run", "html": OPEN},
        {"id": SID, "eyebrow": "Try it", "heading": "The stack and the word, rule by rule",
         "html": PANEL + ["<script>var TW0 = " + ("true" if tw else "false") + ";" + CORE + UI + "</script>"]},
    ]


def write():
    for tw, m in TWINS.items():
        p = os.path.join(HERE, "..", "..", m, "status.json")
        raw = open(p).read()
        d = json.loads(raw)
        secs = [s for s in d["explainer"]["sections"] if s["id"] != SID]
        k = next(i for i, s in enumerate(secs) if s["id"] == "open")
        secs[k:k + 1] = sections(tw)
        d["explainer"]["sections"] = secs
        ind = 1 if raw.startswith('{\n "') else 2
        open(p, "w").write(json.dumps(d, indent=ind, ensure_ascii=False) + "\n")
        print(m, "sections written at", k)


def check(N):
    for tw, m in TWINS.items():
        n, names = machine_check(tw, N)
        print(f"{m}: the map agrees with the machine (whole tape) after each of {N} rules, to step {n:,}; rules {names}")
        js = CORE + r"""
var m = smStart(%s), out = [];
function show() { var w = []; for (var i = m.W.length - 1; i >= 0; i--) w.push(m.W[i]); return m.mode + " " + m.S.slice().reverse().join("") + " " + w.join("").replace(/0+$/, "") + " " + m.steps; }
for (var j = 0; j < %d; j++) { if (!smNext(m)) { out.push("STUCK"); break; } if (j < 30000 || j === %d - 1) out.push(show()); }
console.log(out.join("\n"));
""" % ("true" if tw else "false", N, N)
        got = subprocess.run(["node", "-e", js], capture_output=True, text=True, check=True).stdout.split("\n")[:-1]
        mode, l, w, n = START
        for j in range(N):
            mode, l, w, k, name = step(mode, l, w, tw)
            n += k
            if j < 30000 or j == N - 1:
                want = f"{mode} {''.join(l)} {''.join(map(str, trim(w)))} {n}"
                line = got[j] if j < 30000 else got[-1]
                if line != want:
                    sys.exit(f"{m}: rule {j + 1} differs:\n page {line[:200]}\n py   {want[:200]}")
        print(f"{m}: the page's code agrees with the map at every one of the first {min(N, 30000)} rules and after {N}")


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "write":
        write()
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        sys.exit(__doc__)
