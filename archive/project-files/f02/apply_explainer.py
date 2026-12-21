#!/usr/bin/env python3
"""Explainer sections (with two interactive widgets) for 60498 and 32161.  Idempotent."""
import json
H='/home/user/busy-beaver-explorer/holdouts'
A='1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---'; Bm='1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---'
BTN='style="font:13px var(--body);padding:3px 9px;cursor:pointer"'
W1='''
<div id="vl-box" style="border:1px solid var(--line);border-radius:8px;padding:10px;background:var(--surface)">
 <div style="display:flex;flex-wrap:wrap;gap:6px;align-items:center;margin-bottom:8px">
  <button id="vl-reset" type="button" '''+BTN+'''>reset</button>
  <button id="vl-prev" type="button" '''+BTN+'''>&#9664;</button>
  <button id="vl-next" type="button" '''+BTN+'''>step &#9654;</button>
  <button id="vl-round" type="button" '''+BTN+'''>next round</button>
  <button id="vl-play" type="button" '''+BTN+'''>play</button>
  <span id="vl-info" style="font:12px var(--mono);color:var(--fg2)"></span>
 </div>
 <div id="vl-tape" style="font:14px/1.9 var(--mono);word-break:break-all;min-height:3.8em"></div>
 <p id="vl-note" style="font-size:13px;color:var(--fg2);margin:8px 0 0;min-height:2.6em"></p>
</div>
<script>
(function () {
  var frames = [], cur = 0, timer = null, MAXR = 12;
  function build() {
    var t = [1], r, halted = false;
    function snap(round, i, len, note, depth) { frames.push({ round: round, t: t.slice(), i: i, len: len, note: note, depth: depth }); }
    function v(round, i, depth) {
      while (t.length < i + 5) t.push(0);
      if (t[i] === 0) { t[i] = 1; snap(round, i, 1, "0 becomes 1. The visit ends here.", depth); return; }
      if (t[i + 1] === 0 && t[i + 2] === 0) { t[i] = 0; snap(round, i, 3, "100 becomes 000 (a digit flips to 0 and carries): one visit goes on to the stream behind.", depth); v(round, i + 3, depth + 1); return; }
      if (t[i + 1] === 1 && t[i + 2] === 0) { t[i] = 0; t[i + 1] = 0; snap(round, i, 3, "110 becomes 000: one visit goes on to the stream behind.", depth); v(round, i + 3, depth + 1); return; }
      if (t[i + 1] === 0 && t[i + 2] === 1 && t[i + 3] === 0) {
        snap(round, i, 4, "1010, a doubler: it stays, and the stream behind gets a first visit ...", depth); v(round, i + 4, depth + 1);
        snap(round, i, 4, "... and a second visit, from the same doubler.", depth); v(round, i + 4, depth + 1); return; }
      halted = true; snap(round, i, 4, "1011: the trap. The machine halts.", depth);
    }
    snap(1, -1, 0, "The word after the start: S = 1. Each round puts 10 in front and makes one visit.", 0);
    for (r = 1; r <= MAXR && !halted; r++) {
      t = [1, 0].concat(t); while (t.length && t[t.length - 1] === 0) t.pop();
      snap(r, 0, 2, "Round " + r + ": 10 is put in front of the word. Now one visit to the whole stream.", 0);
      v(r, 0, 0);
    }
  }
  function $(id) { return document.getElementById(id); }
  function show() {
    var f = frames[cur], h = "", k, c, n = f.t.length; while (n > 0 && f.t[n - 1] === 0 && n > f.i + f.len) n--;
    for (k = 0; k < n; k++) {
      c = f.t[k];
      if (k >= f.i && k < f.i + f.len) h += '<span style="background:var(--head);color:#fff;padding:2px 1px">' + c + "</span>";
      else h += '<span style="padding:2px 1px;color:' + (c ? "var(--ink)" : "var(--muted)") + '">' + c + "</span>";
    }
    $("vl-tape").innerHTML = h + '<span style="color:var(--muted)"> 000&hellip;</span>';
    $("vl-note").textContent = f.note;
    $("vl-info").textContent = "round " + f.round + " · frame " + (cur + 1) + "/" + frames.length + (f.depth ? " · nested " + f.depth + " deep" : "");
  }
  function go(d) { cur = Math.max(0, Math.min(frames.length - 1, cur + d)); show(); }
  function stop() { if (timer) { clearInterval(timer); timer = null; $("vl-play").textContent = "play"; } }
  build();
  $("vl-next").onclick = function () { stop(); go(1); };
  $("vl-prev").onclick = function () { stop(); go(-1); };
  $("vl-reset").onclick = function () { stop(); cur = 0; show(); };
  $("vl-round").onclick = function () { stop(); var r = frames[cur].round, k = cur + 1; while (k < frames.length - 1 && !(frames[k].round > r && frames[k].i === 0 && frames[k].len === 2)) k++; cur = Math.min(k, frames.length - 1); show(); };
  $("vl-play").onclick = function () { if (timer) { stop(); return; } $("vl-play").textContent = "pause"; timer = setInterval(function () { if (cur >= frames.length - 1) stop(); else go(1); }, 450); };
  show();
})();
</script>
'''
W2='''
<div id="vc-box" style="border:1px solid var(--line);border-radius:8px;padding:10px;background:var(--surface)">
 <div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center;margin-bottom:8px">
  <label style="font:13px var(--body)">round <input id="vc-k" type="range" min="1" max="3000" value="40" style="vertical-align:middle;width:220px"></label>
  <button id="vc-minus" type="button" '''+BTN+'''>&minus;1</button><button id="vc-plus" type="button" '''+BTN+'''>+1</button>
  <span id="vc-info" style="font:12px var(--mono);color:var(--fg2)"></span>
 </div>
 <div id="vc-row" style="display:flex;flex-wrap:wrap;gap:4px 3px;align-items:flex-end;max-height:19em;overflow:auto"></div>
 <p id="vc-note" style="font-size:13px;color:var(--fg2);margin:8px 0 0"></p>
</div>
<script>
(function () {
  // the same pass as `scan` in VisitCheck.lean: the count of visits is 2^e - c
  function pass(s, trace) {
    s = s.slice(); var e = 0, c = 0, i = 0, out = [], a, b, d, odd, guard = 0;
    function cnt() { return e < 30 ? String(Math.pow(2, e) - c) : "2^" + e + (c ? "−" + c : ""); }
    while (guard++ < 10000000) {
      if (e < 30 && Math.pow(2, e) - c <= 0) break;
      while (s.length < i + 4) s.push(0);
      a = s[i]; b = s[i + 1]; d = s[i + 2]; odd = e === 0 ? 1 : c % 2;
      if (a === 1 && d === 0) {            // 100 or 110: a digit
        if (trace) trace.push(["" + a + b + d, cnt(), "d", e]);
        out.push(1 - odd, 0, 0); c = e === 0 ? c : Math.floor(c / 2); e = Math.max(e - 1, 0); i += 3;
      } else if (a === 0 && b === 0 && d === 0) {
        if (trace) trace.push(["000", cnt(), "d", e]);
        out.push(odd, 0, 0); c = e === 0 ? 1 : Math.floor((c + 1) / 2); e = Math.max(e - 1, 0); i += 3;
      } else if (a === 1 && b === 0 && d === 1) {
        if (s[i + 3] === 1) { if (trace) trace.push(["1011", cnt(), "x", e]); return null; }
        if (trace) trace.push(["1010", cnt(), "l", e]);
        out.push(1, 0, 1, 0); e += 1; c *= 2; i += 4;
      } else if (a === 0) { s[i] = 1; c += 1; }   // the first visit writes the 1
      else return null;
    }
    out = out.concat(s.slice(i)); while (out.length && out[out.length - 1] === 0) out.pop();
    return out;
  }
  var words = [[1]];           // words[k] = the word before round k+1
  function word(k) { while (words.length <= k) words.push(pass([1, 0].concat(words[words.length - 1]), null)); return words[k]; }
  function $(id) { return document.getElementById(id); }
  function show() {
    var k = +$("vc-k").value, tr = [], w = word(k - 1), nw = pass([1, 0].concat(w), tr), h = "", j, t, col, big = "1", bige = 0;
    for (j = 0; j < tr.length; j++) {
      t = tr[j]; col = t[2] === "l" ? "var(--head)" : (t[2] === "x" ? "#b00020" : "var(--muted)");
      if (t[3] > bige) { bige = t[3]; big = t[1]; }
      h += '<span style="display:inline-block;text-align:center"><span style="display:block;font:10px var(--mono);color:var(--fg2)">' + t[1] + '</span><span style="display:inline-block;padding:1px 4px;border-radius:4px;color:#fff;background:' + col + ';font:12px var(--mono)">' + t[0] + "</span></span>";
    }
    $("vc-row").innerHTML = h;
    $("vc-info").textContent = "round " + k + " · word of " + (nw ? nw.length : "?") + " cells · " + tr.length + " blocks touched · largest count " + big;
    $("vc-note").textContent = "Above each block: how many visits reach it in this round. Orange blocks (1010) double the count, grey blocks (digits) halve it. Replaying the visits one by one would take that many steps; the pass takes one step per block.";
  }
  $("vc-k").oninput = show;
  $("vc-plus").onclick = function () { $("vc-k").value = Math.min(3000, +$("vc-k").value + 1); show(); };
  $("vc-minus").onclick = function () { $("vc-k").value = Math.max(1, +$("vc-k").value - 1); show(); };
  show();
})();
</script>
'''
TABLE="<div style=\"overflow-x:auto\"><table class=\"tbl\"><thead><tr><th>the stream begins</th><th>after the visit</th><th>Lean</th></tr></thead><tbody><tr><td><code>0 s</code></td><td><code>1 s</code></td><td><code>V_0</code></td></tr><tr><td><code>100 s</code></td><td><code>000</code> then one visit to <code>s</code></td><td><code>V_100</code></td></tr><tr><td><code>110 s</code></td><td><code>000</code> then one visit to <code>s</code></td><td><code>V_110</code></td></tr><tr><td><code>1010 s</code></td><td><code>1010</code> then two visits to <code>s</code></td><td><code>V_1010</code></td></tr><tr><td><code>1011 s</code></td><td>the machine halts</td><td><code>V_1011_halts</code></td></tr></tbody></table></div>"
for m,full,twin in ((A,True,Bm),(Bm,False,A)):
    if full:
        forms=("<p>In this machine the two forms behave identically: every rule in the table holds for a visit entered in C and for a visit entered in F (<code>W_0</code>, <code>W_100</code>, <code>W_110</code>, <code>W_1010</code>, <code>W_1011_halts</code>). Its twin is less tidy, which is why the abstract system below carries a small side condition that this machine never needs.</p>")
    else:
        forms=("<p>In this machine the two forms are <em>not</em> the same. Entered in F, a visit obeys the rules for <code>0</code>, <code>100</code>, <code>1010</code> and <code>1011</code>, but on <code>1100 s</code> it writes <code>1010</code> and visits <code>s</code> once (<code>W_1100</code>), and on <code>1101</code> and <code>111</code> it has no rule of this shape at all. The only place an F visit is ever made is the first of the two visits behind a doubler. So the doubler rule is only claimed when the stream behind the doubler does not start with <code>11</code>. Two things make that harmless: Lean proves that after two visits a stream never starts with <code>11</code> (<code>av2_guard</code>), and the checker tests the condition every single time it uses the rule.</p>")
    secs=[
     {"id":"visitlaw","eyebrow":"The whole machine in a few rules","heading":"The visit law",
      "html":["<p>Forget the six states for a moment. Call everything from some cell to the right a <em>stream</em>. Whenever the head stands on a 0 with another 0 behind it and a stream in front, it wanders off into the stream and comes back out two cells further left, and the only thing that has changed is the stream. That excursion is a <em>visit</em>. What a visit does depends only on how the stream begins:</p>",
              TABLE,
              "<p>So a block <code>000</code>/<code>100</code> is a <b>binary digit</b>: it flips on every visit and passes every second visit on. A block <code>1010</code> is a <b>doubler</b>: it passes every visit on twice. A block <code>1011</code> is a <b>trap</b>. The run from blank tape is a sequence of <em>rounds</em>: the tape is <code>0<sup>&infin;</sup> A&gt; 1 0 0 S</code>, and one round puts <code>1 0</code> in front of the word S and makes one visit. Step through the first rounds:</p>",
              W1,
              "<p>These rules were first found for three sister machines, which busycoq PR59 proves to halt. This machine did not seem to fit: its visits start one cell further right, and they come in <b>two forms</b>, entered in state C or in state F. Running the table symbolically on every short beginning of a stream gives the rules for both forms, each as a Lean theorem that holds for every stream and every tape to the left.</p>",
              forms]},
     {"id":"counting","eyebrow":"The shortcut","heading":"Counting visits instead of making them",
      "html":["<p>After k rounds the word begins with about k/2 doublers, so about 2<sup>k/2</sup> visits reach the blocks behind them. Nobody can replay that. But the visits to one block are all alike, so it is enough to carry their <em>number</em> through the word, block by block, in one pass:</p>",
              "<ul><li>through a doubler <code>1010</code>, n visits become 2n;</li><li>through a digit, n visits become n/2 (rounded up or down, depending on the digit), and the digit ends up as the parity of n;</li><li>a <code>0</code> where a block should start takes one visit to become a <code>1</code>, and then the block behaves as above;</li><li>if a positive count reaches <code>1011</code>, the machine halts.</li></ul>",
              "<p>The counts are huge but simple: each is a power of two minus a small number. Kept as a pair e, c standing for 2<sup>e</sup> &minus; c, doubling is e+1 and halving is e&minus;1, and every step of the pass is a few operations on small numbers. Pick a round and look at the counts:</p>",
              W2,
              "<p>The digits count the visits back down, so the count is small again at the right end of the word, where the word grows by a block now and then. For 161,210 rounds no pass ever meets <code>1011</code>. In round 161,211 one does, in a word of 1,001,253 cells.</p>"]},
     {"id":"haltproof","eyebrow":"Why we are sure","heading":"Three layers, each checked by Lean",
      "html":["<p>The argument is a chain, and Lean's kernel checks every link except the last computation:</p>",
              "<div style=\"overflow-x:auto\"><table class=\"tbl\"><thead><tr><th>layer</th><th>what it says</th><th>checked by</th></tr></thead><tbody>"
              "<tr><td>1. The machine obeys the rules</td><td>For every stream and every left tape, a visit in either form does what the table says, and a round is one visit (<code>Visit.lean</code>, generated from the transition table).</td><td>kernel</td></tr>"
              "<tr><td>2. The shortcuts are right</td><td>For the rules as an abstract rewriting system, with no machine in it: n visits to a digit or a doubler do what the counting rules say (<code>VisitLaw.lean</code>).</td><td>kernel</td></tr>"
              "<tr><td>3. The program computes the shortcuts</td><td>The one-pass program <code>scan</code> returns exactly what the abstract system gives; so if the program reports a halting round, the machine halts (<code>VisitCheck.lean</code>, <code>Law.lean</code>).</td><td>kernel</td></tr>"
              "<tr><td>The run itself</td><td>The program, run for 161,210 rounds, then finds the trap in the next round (<code>VisitRun.lean</code>).</td><td>compiled code (<code>native_decide</code>)</td></tr>"
              "</tbody></table></div>",
              "<p>The run is about 10<sup>11</sup> list operations, too many for the kernel, so Lean compiles the program and trusts the outcome of the evaluation. It is cut into <b>ten segments</b>: each says \"so many rounds take this word to that word\", with the words at the boundaries (up to a million cells) written into the proof as numbers, and a small kernel-checked lemma chains the segments. Each segment takes 10 to 30 minutes and can be checked on its own.</p>",
              f"<p><b>The same round as three sister machines.</b> The machines that busycoq PR59 proves to halt (in Rocq) obey the same law and halt in the same round, 161,211. The proof here does not use PR59, which makes the agreement a useful cross-check. The twin machine <code>{twin}</code> has its own Lean theorem, proved from its own table; nothing is inferred from one machine to the other.</p>",
              "<p><b>What is not known:</b> the number of steps. The checker counts visits, not steps; the halt is far beyond any direct simulation.</p>"]}]
    p=f'{H}/{m}/status.json'; st=json.load(open(p)); ex=st['explainer']
    ex['sections']=[x for x in ex['sections'] if x.get('id') not in ('visitlaw','counting','haltproof')]
    ex['sections'][0:0]=secs
    json.dump(st,open(p,'w'),indent=1,ensure_ascii=False)
print('ok')
