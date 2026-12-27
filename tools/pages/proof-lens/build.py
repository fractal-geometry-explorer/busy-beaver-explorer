#!/usr/bin/env python3
"""Write the "How the proof works" sections of the machines decided by busycoq 137, 157, 158 and 159.

Each section explains the merged Rocq proof in plain words and embeds a panel that runs the bare machine in the
browser and stops at the configurations the proof talks about (core.js, lenses.js, ui.js; `node check.js` runs
the same detectors in Node). Also adds a note on the merged form of busycoq 156. Idempotent: rerun after editing,
then `python3 holdouts/build_pages.py MACHINE ...`.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
UP = "https://github.com/ccz181078/busycoq"
SRC = "https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/main/tools/pages/proof-lens"
ASOF = "Status as of 21 December 2026."

M157 = "1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD"
M73 = "1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---"
M348 = "1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---"
M22 = "1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB"
M21 = "1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC"
M436 = "1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF"
M137 = "1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE"
M156 = "1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA"


def read(name):
    with open(os.path.join(HERE, name)) as f:
        return "\n".join(l for l in f.read().split("\n") if not l.startswith("if (typeof module"))


def script(init):
    return "<script>\n(function(){\n" + read("core.js") + "\n" + read("lenses.js") + "\n" + read("ui.js") + "\n" + init + "\n})();\n</script>"


def link(m, text=None):
    return f'<a href="../{m}/explainer.html"><code>{text or m}</code></a>'


def pr(n):
    return f'<a href="{UP}/pull/{n}">busycoq pull request {n}</a>'


def file(f):
    return f'<a href="{UP}/blob/BB6/verify/{f}"><code>{f}</code></a>'


def panel(pid):
    return f'<div class="panel" id="{pid}"></div>'


# ---------------------------------------------------------------- busycoq 157 (SOBC157.v)

JS157 = r"""
var big = function (v) { var s = v.toString(); return s.length > 14 ? s.slice(0, 6) + '&hellip;' + s.slice(-4) + ' <span class="small">(' + s.length + ' digits)</span>' : PL.fmt(Number(v)); };
var bits = function (b) {
  if (!b.length) return '[ ]';
  if (b.length <= 24) return b.join('');
  var out = [], i = 0;
  while (i < b.length) { var j = i; while (j < b.length && b[j] === b[i]) j++; out.push(j - i > 2 ? b[i] + '<sup>' + PL.fmt(j - i) + '</sup>' : b.slice(i, j).join('')); i = j; }
  return out.join(' ');
};
var last = null, same = 0;
PLPanel({ id: '__ID__', tm: '__TM__', mask: 1 << __STATE__, detect: PLX.sobc157(__STATE__, __DIR__),
  head: ['step', 'a', 'carries left n', 'a + n', 'b', 'height(b)', 'a + n + 4&middot;2<sup>|b|</sup>', 'Fit'],
  presets: [1e6, 7e7, 3e8], next: 3e8, maxRows: 400,
  cap: 'Each row is a moment when the head is in state __QN__ at the end of the tape with the rest blank, and the cells read as <code>(10)<sup>a</sup> 11 u</code>. The counter <code>u</code> still has n carries to make; after them the configuration is <code>X (a + n) b</code>. Rows with n = 0 are the proof&rsquo;s <code>X a b</code> themselves. After the first 30 moments with the same a + n, only every thousandth is listed.',
  row: function (e) {
    var key = e.target.toString() + '/' + e.b.join('');
    if (key === last) same++; else { last = key; same = 0; }
    if (same > 30 && same % 1000 && !e.isX) return null;
    var f = e.fit;
    return [PL.fmt(e.n), PL.fmt(e.a), big(e.carries), big(e.target), '<code>' + bits(e.b) + '</code>', big(f.height), big(f.bound),
      f.ok ? '<b style="color:#1a7f37">yes</b>' : '<b style="color:#b42318">no</b>' + (f.last1 ? '' : ' (b ends in 0)')];
  } });
"""

CALC157 = r"""
var root = document.getElementById('__ID__');
root.innerHTML = '<div class="controls"><label class="small">b = <input id="__ID__b" value="000001011" size="28" style="font-family:var(--mono)"></label> <label class="small">a = <input id="__ID__a" value="1471" size="10"></label></div><div id="__ID__out" class="log" style="font-family:var(--mono);font-size:13px"></div>';
function upd() {
  var s = document.getElementById('__ID__b').value.replace(/[^01]/g, ''), a;
  try { a = BigInt(document.getElementById('__ID__a').value.replace(/[^0-9]/g, '') || '0'); } catch (e) { a = 0n; }
  var b = s.split('').map(Number), c = PLX.blockChain(b), f = PLX.fit(b, a), out = [];
  out.push('groups 0<sup>r</sup>1 from the right: h = 6');
  c.steps.forEach(function (t) { out.push(t.bad ? 'r = ' + t.r + ': not allowed, r &ge; h = ' + t.h + ' (an invalid run)' : 'r = ' + t.r + ': h = 2<sup>' + (t.r + 1) + '</sup>&middot;(' + t.h + ' &minus; ' + t.r + ') = ' + PL.fmt(t.h2)); });
  if (!b.length || b[b.length - 1] !== 1) out.push('b does not end in 1: Fit fails');
  out.push('height(b) = ' + f.height.toLocaleString('en-US') + (c.ok ? '' : ' (with too long a run the proof&rsquo;s <code>half</code> counts 0 there)'));
  out.push('a + 4&middot;2<sup>|b|</sup> = ' + a.toLocaleString('en-US') + ' + ' + (4n << BigInt(b.length)).toLocaleString('en-US') + ' = ' + f.bound.toLocaleString('en-US'));
  out.push('Fit b a: ' + (f.ok ? '<b style="color:#1a7f37">holds</b>' : '<b style="color:#b42318">fails</b>'));
  document.getElementById('__ID__out').innerHTML = out.join('<br>');
}
document.getElementById('__ID__b').oninput = upd; document.getElementById('__ID__a').oninput = upd; upd();
"""

PERM = {M73: ("A", {"A": "C", "B": "D", "C": "E", "D": "F", "E": "B", "F": "A"}, "C", "fromC0"),
        M348: ("E", {"A": "D", "B": "E", "C": "F", "D": "B", "E": "C", "F": "A"}, "D", "fromD0")}


def sec157(me):
    core = me == M157
    q, dirn = ("C", 1) if core else (PERM[me][0], -1)
    state = ord(q) - 65
    side = "right" if core else "left"
    intro = (
        f"<p>This is {pr(157)} by sennemmi, a Rocq translation of their Lean 4 proof. The busycoq maintainer merged it"
        " into the BB6 branch on 18 December 2026 and consolidated its three files into one, "
        f"{file('SOBC157.v')} (658 lines), which proves that all three machines of this table never halt. We compiled"
        " it here (see the ledger). Below is how it works, with a panel that watches the proof&rsquo;s invariant on the"
        " real run in your browser.</p>")
    if not core:
        mp = ", ".join(f"{a}&rarr;{b}" for a, b in PERM[me][1].items())
        intro += (
            f"<p><b>A mirrored copy.</b> This machine is {link(M157)} mirrored left to right, with its states renamed"
            f" ({mp}). So its run from the blank tape is that machine&rsquo;s run started in state {PERM[me][2]}, read"
            f" right to left, and state {q} here plays the role of C there. Its proof in {file('SOBC157.v')} is ten"
            f" lines: Rocq checks the renaming transition by transition and reuses <code>{PERM[me][3]}</code>, the"
            " proof for that start.</p>")
    html = [intro,
        f"<p><b>Reading the tape.</b> Look at the moments when the head is in state {q} at the {'left' if core else 'right'}"
        f" end of the tape, with nothing but blanks behind it. Read the cells ahead of it ({side}ward) in 3-cell digits,"
        " <code>b 1 1</code> for a bit <code>b</code>, and one closing <code>1</code>. Call the bits <code>w</code>. The"
        " proof&rsquo;s configurations have <code>w = (10)<sup>a</sup> 11 u</code>: a run of <code>a</code> pairs"
        " <code>10</code>, which is the block that grows at the end of the tape, and then a counter word <code>u</code>.</p>",
        "<p><b>Counting down.</b> The proof&rsquo;s relation <code>num u n b</code> reads <code>u</code> two bits at a"
        " time as a binary number <code>n</code>, the carries still to make, and a word <code>b</code>. Each carry is"
        " one sweep: <code>a</code> goes up by one and <code>n</code> down by one, so <code>a + n</code> stays fixed"
        " (<code>finish_num</code>). When <code>n</code> reaches 0 the counter is in its plain form"
        " <code>I(b) = 1 b<sub>1</sub> 1 b<sub>2</sub> &hellip; 1</code>, and the proof calls the configuration"
        " <code>X a b</code>.</p>",
        "<p><b>The budget.</b> The invariant is <code>X a b</code> with <code>a &gt; 0</code> and <code>Fit b a</code>:"
        " <code>b</code> ends in 1, and <code>height(b) &lt; a + 4&middot;2<sup>|b|</sup></code>. The height is a"
        " product over the zero runs of <code>b</code>. Read <code>b</code> as groups <code>0<sup>r</sup>1</code> from"
        " its right end, start at <code>h = 6</code>, and map <code>h</code> to <code>2<sup>r+1</sup>&middot;(h &minus;"
        " r)</code> for each group, which is allowed only while <code>r &lt; h</code> (the inductive <code>Block</code>).</p>",
        "<p><b>Closure.</b> From any <code>X a b</code> in the invariant the machine reaches another one"
        " (<code>close</code>). One case split carries it. If <code>b</code> has a valid decomposition with budget"
        " <code>h &ge; a</code>, the counter runs out and comes back with a word that fits (<code>evalX</code>,"
        " <code>outlet</code>). If <code>a</code> overshoots the budget, or a zero run is too long, a separate lemma"
        " (<code>resolve</code>) shows that the result fits too. So the proof never computes what a top event does,"
        " the rare moment when a carry runs off the last digit and the counter is rebuilt much wider. Whatever it does,"
        " it lands back inside the inequality. A configuration that always moves on to another configuration of the"
        " same kind never halts (<code>progress_nonhalt</code>).</p>"]
    if core:
        html.append("<p><b>The entry.</b> From the blank tape the run reaches <code>X 6 [1]</code> at step 882 (the proof"
                    " lets Rocq run up to 1,000 steps), and <code>Fit [1] 6</code> holds: <code>height([1]) = 12 &lt; 6 +"
                    " 8</code> (lemma <code>one</code>). The panel finds it, and then the next ones: a + n = 1,471 with"
                    " <code>b = 000001011</code> from step 1,813, and a 447-digit a + n from step 69,401,272.</p>")
    elif me == M348:
        html.append("<p><b>The entry.</b> Started in D, the core machine reaches <code>X 7 [1]</code> within 1,500 steps,"
                    " and <code>Fit [1] 7</code> holds (lemma <code>one 7</code>). Here that moment is step 1,123. The"
                    " panel then shows a + n = 2,687 from step 2,318 and an 814-digit a + n from step 231,327,125.</p>")
    else:
        html.append("<p><b>The entry.</b> Started in C, the core machine reaches, within 6,000 steps, the counter word"
                    " <code>u73 = (01)<sup>11</sup> 1 0 (01)<sup>3</sup> 000</code> with <code>a = 0</code>. Its"
                    " <code>num</code> is 129,023 carries with a 16-bit <code>b</code>, and Rocq checks"
                    " <code>Fit</code> by computation (<code>seed73</code>). Here that moment is step 5,515; the earlier"
                    " moments of the panel come before the counter is set up and are not in the invariant.</p>")
    html += [
        panel("p157run"),
        f"<p><b>Try the budget.</b> Type any <code>b</code> and <code>a</code>. The panel applies the <code>Block</code>"
        " rule group by group and checks <code>Fit</code>. It starts at the second invariant moment of"
        f" {link(M157, 'the core machine')}.</p>",
        panel("p157calc"),
        f"<p>Files: <a href=\"{SRC}\"><code>tools/pages/proof-lens/</code></a> (the panels; <code>node check.js</code>"
        " runs the same detectors on the three machines).</p>",
        script(JS157.replace("__ID__", "p157run").replace("__TM__", me).replace("__STATE__", str(state))
               .replace("__DIR__", str(dirn)).replace("__QN__", q) + CALC157.replace("__ID__", "p157calc")),
    ]
    head = "A budget that every top event respects" if core else "The same budget, on a mirrored copy"
    return {"id": "proof", "eyebrow": "How the proof works", "heading": head, "html": html}


# ---------------------------------------------------------------- busycoq 158 (FT7Pair.v)

JS158 = r"""
var fmtW = function (W) { return W.map(function (it) { return it[0] === 'B' ? 'B ' + PL.fmt(it[1]) + ' ' + PL.fmt(it[2]) : 'J ' + PL.fmt(it[1]); }).join(', '); };
var START = '__START__';
PLPanel({ id: '__ID__', tm: '__TM__', mask: 1 << __STATE__, detect: PLX.ft7(__STATE__, __DIR__),
  head: ['step', 'items W after P0', 'ClA W?'], presets: [__PRESETS__], next: 3e9,
  cap: 'Each row is a moment when the head, in state __QN__, stands on <code>P0</code> and the rest of the tape reads as a list of items. Finding the first rows takes a few seconds; the proof&rsquo;s starting word comes at step __STARTN__.',
  row: function (e) {
    var w = fmtW(e.W), c = PLX.clA(e.W), note;
    if (w === START) note = '<b>the proof&rsquo;s starting word</b>; not yet in the invariant: ' + c.fail;
    else note = c.ok ? '<b style="color:#1a7f37">yes</b>, for M up to ' + PL.fmt(c.Mmax) : 'no: ' + (c.fail || 'needs M &le; ' + PL.fmt(c.Mmax) + ' &lt; 500');
    return [PL.fmt(e.n), '<code>[' + w + ']</code>', note];
  } });
"""

CALC158 = r"""
var root = document.getElementById('__ID__');
root.innerHTML = '<div class="controls"><label class="small">call value G = <input id="__ID__G" value="92" size="8"></label> <label class="small">item <select id="__ID__k"><option>B</option><option>J</option></select></label> <label class="small">z or l = <input id="__ID__z" value="3407" size="8"></label> <label class="small">H = <input id="__ID__H" value="10702" size="8"></label></div><div id="__ID__out" class="log" style="font-size:14px"></div>';
var g = function (s) { return document.getElementById('__ID__' + s); };
function upd() {
  var G = +g('G').value || 0, k = g('k').value, z = +g('z').value || 0, H = +g('H').value || 0;
  g('H').disabled = k === 'J';
  var r = PLX.iCall(G, k === 'B' ? ['B', z, H] : ['J', z]);
  var it = k === 'B' ? 'B ' + z + ' ' + H : 'J ' + z;
  g('out').innerHTML = r ? 'A call with value ' + G + ' meeting <code>' + it + '</code>: rule <b>' + r.rule + '</b>, ' + r.text : 'No rule of the table applies to a call with value ' + G + ' on <code>' + it + '</code>; the invariant guarantees this never happens.';
  if (k === 'B') g('out').innerHTML += '<br><span class="small">&phi;(z, H) = ' + PLX.phi(z, H) + '</span>';
}
['G', 'k', 'z', 'H'].forEach(function (s) { g(s).oninput = upd; }); upd();
"""


def sec158(me):
    core = me == M22
    q, dirn, state = ("C", 1, 2) if core else ("D", -1, 3)
    start = "B 3,407 10,702" if core else "B 4,077 12,696, B 14,721 69,982"
    startn = "54,486,506" if core else "2,219,125,345"
    html = [
        f"<p>This is {pr(158)} by ddwalias. The busycoq maintainer merged it into the BB6 branch on 18 December 2026"
        f" and consolidated its two proofs into one file, {file('FT7Pair.v')} (2,054 lines, &ldquo;fractal type"
        f" 7&rdquo;), which proves both {link(M22)} and {link(M21)}. We compiled it here (see the ledger). Below is"
        " how it works, with a panel that runs the machine in your browser and a calculator for the proof&rsquo;s call"
        " table.</p>"]
    if not core:
        html.append(
            f"<p><b>A mirrored copy.</b> This machine is {link(M22)} mirrored left to right, with its states renamed"
            " (A&rarr;E, B&rarr;A, C&rarr;B, D&rarr;C, E&rarr;D, F&rarr;F). So its run from the blank tape is that"
            " machine&rsquo;s run started in state E, read right to left, and state D here plays the role of C there."
            " The file proves the renaming and then runs the same evaluator and invariant from a different starting"
            " word.</p>")
    html += [
        f"<p><b>Items.</b> Far enough into the run, at the moments that matter, the head is in state {q} and the tape"
        f" {'right' if core else 'left'} of it reads as a fixed prefix <code>P0 = 0 1<sup>20</sup> 00 1<sup>93</sup></code>"
        " followed by a list of items: blocks <code>B z H = 0<sup>z</sup> 11 00 1<sup>H+1</sup></code> and joints"
        " <code>J l = 00 1<sup>l+1</sup></code>. The panel lists these moments in the real run.</p>",
        panel("p158run"),
        "<p><b>Calls and returns.</b> From <code>P0</code> the head walks into the list carrying a value <code>G</code>"
        " (a run of ones) and comes back with a value <code>g</code>: a call and its return. What a call does to one"
        " item is a table of seven rules (<code>iCall</code>), each a lemma about the machine. A long block lets the"
        " call through and returns <code>3G + 4</code> (rule E1). A short block of the right residue opens an inner"
        " call with the block&rsquo;s own value and resumes when that returns (x5, E20, E22), so calls nest. Long odd"
        " joints and blocks with <code>z = 3</code> open a reset. Try the table below.</p>",
        panel("p158calc"),
        "<p><b>The invariant.</b> <code>ClA M W</code> says that the first item is a block with <code>z &ge; M</code>,"
        " where <code>M &ge; 500</code>, and that every item satisfies <code>Tail</code>: a congruence"
        " (<code>z &equiv; 3</code> and <code>H &equiv; 2 mod 8</code>, or the reset cases) and the inequality"
        " <code>M + 3g + 2z &le; H + &phi;(z, H)</code> between the value <code>g</code> of the call or return just"
        " before the item and the item&rsquo;s own sizes. The credit <code>&phi;(z, H) = 8&middot;[H &equiv; 0 mod 3] +"
        " 8&middot;[z &equiv; 1 mod 3]</code> is at most 16; it pays for the residues lost when a call crosses a"
        " block. Calls still open are kept on an inductive stack, each with a proved continuation saying that its"
        " return keeps <code>Tail</code>. Three kinds of return suffice: <code>g&prime; = 3G + 4</code>,"
        " <code>3G &minus; 4</code> or <code>3G &minus; 12</code>, or a reset.</p>",
        f"<p><b>Getting there.</b> The early run is not in the invariant yet; the panel&rsquo;s last column says which"
        f" condition fails. So the proof computes the start. The run reaches the word <code>[{start}]</code> at step"
        f" {startn}. From there a checked evaluator of the block machine runs {'389 + 396' if core else '392 + 396'}"
        " &ldquo;waves&rdquo; of calls by <code>vm_compute</code>, storing no trace (the cache and the paths into the"
        " invariant are recomputed), and ends at two cache entries for which the arithmetic check"
        " <code>barrierOK</code> holds. From there <code>ClA</code> holds with <code>M &ge; 500</code>, and the invariant"
        " carries the run on forever.</p>",
        f"<p>Files: <a href=\"{SRC}\"><code>tools/pages/proof-lens/</code></a> (the panels; <code>node check.js</code>"
        " runs the same detectors).</p>",
        script(JS158.replace("__ID__", "p158run").replace("__TM__", me).replace("__STATE__", str(state))
               .replace("__DIR__", str(dirn)).replace("__QN__", q).replace("__START__", start)
               .replace("__STARTN__", startn).replace("__PRESETS__", "6e8" if core else "6e8, 2.3e9")
               + CALC158.replace("__ID__", "p158calc")),
    ]
    head = "Calls and returns, kept in check by one inequality" if core else "The same calls, on a mirrored copy"
    return {"id": "proof", "eyebrow": "How the proof works", "heading": head, "html": html}


# ---------------------------------------------------------------- busycoq 159 (Return436.v)

JS159 = r"""
var seedN = 625, k0 = null;
PLPanel({ id: '__ID__', tm: '__TM__', mask: 1, detect: PLX.ret436,
  head: ['return', 'step', 'the right half-tape at the return'], presets: [1e5, 1e7], next: 1e9, maxRows: 600,
  cap: 'Each row is a return: the head in state A just right of <code>01010</code>, with the blank tape beyond. The word uses <code>x</code> = 01, <code>d</code> = 0111 and <code>M</code> = 01001001; other cells are written out. Returns are numbered from the seed, as in the proof.',
  row: function (e, k) {
    if (e.n === seedN) k0 = k;
    var num = k0 === null ? '(' + (k - 11) + ')' : PL.fmt(k - k0);
    var w = PLX.word436(e.r);
    if (w.length > 900) w = w.slice(0, 900) + ' &hellip;';
    return [num + (e.n === seedN ? ' <b>seed</b>' : ''), PL.fmt(e.n), '<code style="word-break:break-all">' + w + '</code>'];
  } });
"""


def sec159():
    html = [
        f"<p>This is {pr(159)} by wildfire032. The busycoq maintainer merged it into the BB6 branch on 18 December 2026"
        f" and replaced its 1,331-line proof by a simplified one of 661 lines, {file('Return436.v')} (436 is the"
        " machine&rsquo;s number in an older list). We compiled it here in 170 s (see the ledger). Below is how it"
        " works, with a panel that counts the returns on the real run in your browser.</p>",
        "<p><b>Returns.</b> The left end of the tape is blank almost all the time. Each time the head comes back to it,"
        " it turns on the same few cells: it arrives as <code>&lt;A 101</code> and leaves as <code>01010 A&gt;</code>,"
        " with the left end as it was (<code>restore</code>). So the run is a sequence of returns, and each return"
        " changes only the right half of the tape. The proof counts returns, not steps.</p>",
        "<p><b>Words.</b> The right half-tape is a word in <code>x = 01</code>, <code>d = 0111</code> and single cells,"
        " with long runs of <code>x</code> and <code>d</code> stored as binary numbers. At step 625, at a return, it is"
        " the seed <code>M d<sup>3</sup> x 1 d x 1 x d 1 1</code>, where <code>M = 01001001</code>"
        " (<code>boot_ok</code>).</p>",
        panel("p159run"),
        "<p><b>An evaluator that is its own proof.</b> One return can always be simulated exactly on the words, with"
        " runs of <code>01</code> crossed in one move (<code>single</code>, at most 2,000 moves). Many returns at once"
        " come from proved patterns. <code>transfer</code>: in a block <code>M x<sup>1+2i</sup> 001"
        " x<sup>j</sup> 001 &hellip;</code>, every four returns move two copies of <code>x</code> from one gap into"
        " each of the others. <code>drain</code>: using up <code>d</code> copies of <code>0111</code> over"
        " <code>c</code> returns makes <code>2d + c</code> copies of <code>01</code>. When the pattern sits deeper in"
        " the word, the evaluator calls itself on that suffix and counts the suffix&rsquo;s own returns (a nested"
        " plan). Each kind of step is proved sound once (<code>advance_ok</code>), so whatever the evaluator computes"
        " is a proof about the machine. Doubling (<code>solve 23</code>) allows 2<sup>23</sup> nested"
        " reductions.</p>",
        "<p><b>The halt.</b> From the seed, after <code>4&middot;cycles + 3</code> returns, where"
        " <code>cycles</code> is a 379-digit number (about 3.3&middot;10<sup>379</sup> returns in all), the last scan"
        " reaches state E on a 0, which has no transition: the machine halts. Rocq runs the evaluator"
        " (<code>vm_compute</code>) and checks the final word (<code>terminal</code>). Neither the count nor the depth"
        " bound is trusted: if either were wrong, the check would fail.</p>",
        f"<p>Files: <a href=\"{SRC}\"><code>tools/pages/proof-lens/</code></a> (the panel; <code>node check.js</code>"
        " finds the seed at step 625).</p>",
        script(JS159.replace("__ID__", "p159run").replace("__TM__", M436)),
    ]
    return {"id": "proof", "eyebrow": "How the proof works", "heading": "Counting returns to the blank end", "html": html}


# ---------------------------------------------------------------- busycoq 137

JS137 = r"""
var lastK = -1;
PLPanel({ id: '__ID__', tm: '__TM__', mask: 1 << 4, detect: PLX.wall137,
  head: ['step', 'wall: k', 'the other side, from the head'], presets: [1e6, 3e7], next: 1e9, maxRows: 600,
  cap: 'Each row is a moment when the head, in state E, has the pure wall <code>0 1 Z<sup>k+1</sup></code> and then blank tape on its left, and a <code>T</code> on its right. <code>Z</code> = 001 and <code>T</code> = 011, read outward from the head.',
  row: function (e) {
    var w = PLX.word137(e.r); if (w.length > 600) w = w.slice(0, 600) + ' &hellip;';
    var up = lastK >= 0 && e.k === lastK + 3; lastK = e.k;
    return [PL.fmt(e.n), PL.fmt(e.k) + (up ? ' <span class="small">(+3)</span>' : ''), '<code style="word-break:break-all">' + w + '</code>'];
  } });
"""


def sec137():
    html = [
        f"<p>This is {pr(137)} by Alex Havrilla. The busycoq maintainer merged it into the BB6 branch on 19 December"
        " 2026 and replaced its 10,567-line proof by a simplified one of 1,315 lines in the same file,"
        f" {file('M_1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_HHH1RE.v')}. We compiled it here in 355 s (see the ledger)."
        " Below is how it works, with a panel that shows its main shape on the real run in your browser.</p>",
        "<p><b>Tokens.</b> The proof works on the mirror image of the machine. Its tape is two stacks of tokens read"
        " outward from the head: single cells and runs of <code>Z = 001</code> and <code>T = 011</code>, each run"
        " stored as a binary number.</p>",
        "<p><b>The wall and the odometer.</b> One shape carries most of the run. On one side of the head, in state E,"
        " lies a wall <code>0 1 Z<sup>k+1</sup></code> with blank tape beyond it. On the other side lies a counter"
        " made of runs of <code>T</code>, an odometer. Each carry of the odometer sends the head once to the wall and"
        " back, and adds three <code>Z</code>s to it. The proof&rsquo;s macro step <code>begin137</code> counts the"
        " carries <code>n</code> the odometer will make and jumps the wall from <code>k</code> to <code>k + 3n</code>"
        " in one step (<code>wall_carries</code>). In the panel, consecutive rows of one count differ by +3.</p>",
        panel("p137run"),
        "<p><b>The cut.</b> After 137,190 macro steps from the start, the proof cuts the left stack after its first"
        " 102 tokens. Below the cut is the low tape, which the head works on. Above it is the high tape: a run"
        " <code>Z<sup>p+1</sup></code> and a tail <code>t</code>. The proof never simulates the high tape. It gives the"
        " tail a weight <code>w</code> (<code>tailCost</code>) and proves that whenever the head enters the high tape,"
        " the high tape either halts or sends the head back at a bounded loss of credit (<code>SafeM</code>, by"
        " induction on the budget). Then it simulates the low tape for up to 426,000,000 more steps with the credit"
        " <code>p + 1 &minus; 2w</code>, paying for every call into the high tape out of it (<code>flow</code>). The"
        " simulation reaches state F reading 0, which has no transition: the machine halts.</p>",
        "<p>So the halt is exact simulation of what the head can see, plus a potential argument for what it cannot"
        " see. The original pull request listed a schedule of about 100 operations the hidden part would be asked to"
        " do; the maintainer&rsquo;s version needs no schedule and no intermediate tapes. The proof does not say how"
        " many steps the run takes before it halts.</p>",
        f"<p>Files: <a href=\"{SRC}\"><code>tools/pages/proof-lens/</code></a> (the panel; <code>node check.js</code>"
        " runs the same detector).</p>",
        script(JS137.replace("__ID__", "p137run").replace("__TM__", M137)),
    ]
    return {"id": "proof", "eyebrow": "How the proof works", "heading": "Simulate the low tape, budget the high tape", "html": html}


NOTE156 = ("<p><b>Update, 21 December 2026.</b> The maintainer merged pull request 156 on 18 December in another form:"
           f" {file('SOC93.v')} (63 lines) compiles this gap recursion into a one-sided automaton. Each run of ones is"
           " pushed onto one of 45 classes, and busycoq&rsquo;s closed-tape-language checker verifies that the"
           " classes are closed under the machine. The descent argument above is the idea behind it.</p>")


def put(m, sec):
    p = os.path.join(ROOT, "holdouts", m, "status.json")
    with open(p) as f:
        d = json.load(f)
    secs = d["explainer"].setdefault("sections", [])
    secs[:] = [s for s in secs if s["id"] != sec["id"]]
    secs.insert(0, sec)
    with open(p, "w") as f:
        json.dump(d, f, indent=1, ensure_ascii=False)
        f.write("\n")


def main():
    for m in (M157, M73, M348):
        put(m, sec157(m))
    for m in (M22, M21):
        put(m, sec158(m))
    put(M436, sec159())
    put(M137, sec137())
    p = os.path.join(ROOT, "holdouts", M156, "status.json")
    with open(p) as f:
        d = json.load(f)
    s = next(s for s in d["explainer"]["sections"] if s["id"] == "proof")
    s["html"] = [h for h in s["html"] if "Update, 21 December 2026" not in h] + [NOTE156]
    with open(p, "w") as f:
        json.dump(d, f, indent=1, ensure_ascii=False)
        f.write("\n")


if __name__ == "__main__":
    main()
