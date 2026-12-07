"""Write pages/holdouts/<machine>/counter.html: the log-growth counter as an interactive story.

usage: python3 holdouts/1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB/runout/counter_page.py

Signals A, D, F through 3-cell bits, a tick player, the real machine checked against the bit model in the browser,
era changes at the left end, toy eras computed live, and the g(R) strip for R = 0 to 213 from gR_results.txt.
Before writing, it reruns the bit model (the same rules as the page's JavaScript) for R = 0 to 30 and checks the
outcome and exit signal against gR_results.txt.
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MD = os.path.dirname(HERE)
M = os.path.basename(MD)
REPO = os.path.dirname(os.path.dirname(MD))
sys.path.insert(0, os.path.join(REPO, "tools", "pages"))
import hand_style  # noqa: E402

OUT = os.path.join(REPO, "pages", "holdouts", M, "counter.html")
TOP = "aabbabbaabbbbaaaaaaaaaaaaaab"  # from the left (most significant first), lean/Era.lean
ERAS = [  # counter/README.md, "What the event is: an era change" (from early.c)
    [2, 12, 2], [3, 32, 1], [6, 124, 7], [11, 360, 13], [28, 2126, 49], [541, 1075230, 1537]]


def signal_out(R):
    """Ticks of a counter: the top above R zero bits, one F per tick, until a signal leaves the top."""
    b = [0] * R + [1 if c == "b" else 0 for c in reversed(TOP)]
    t = 0
    while True:
        t += 1
        sig, j = "F", 0
        while sig:
            if j == len(b):
                return sig, t
            if sig == "F":
                sig = "F" if b[j] else "A"
                b[j] ^= 1
            elif sig == "A":
                sig = "D" if b[j] else None
            else:
                sig = "A" if b[j] else "F"
            j += 1


def rows():
    out = []
    for line in open(os.path.join(HERE, "gR_results.txt")):
        m = re.match(r"R (\d+) m (\d+) \|u\| (\d+)\s+(\w+) \(exit (\w)\)\s+symbols into P (\d+)", line)
        if m:
            out.append([int(m[1]), int(m[2]), int(m[3]), m[5], int(m[6])])
    assert [r[0] for r in out] == list(range(214)), "gR_results.txt should list R = 0 to 213"
    return out


EXTRA_CSS = r"""
.bits{display:flex;flex-wrap:wrap;gap:3px;align-items:flex-end;margin:10px 0}
.bt{display:flex;flex-direction:column;align-items:center;gap:2px;cursor:pointer;user-select:none}
.bt .c3{display:flex;gap:1px}
.bt .c3 i{display:block;width:9px;height:15px;border-radius:2px;border:1px solid var(--line-strong);background:var(--cell0)}
.bt .c3 i.o{background:var(--ink);border-color:var(--ink)}
.bt .v{font:600 .72rem var(--mono);color:var(--fg2)}
.bt.top .c3{box-shadow:0 -3px 0 var(--computed)}
.bt.hit .c3{box-shadow:0 -3px 0 var(--accent)}
.sg{font:700 .8rem var(--mono);min-height:1.1em;text-align:center}
.sg.A{color:var(--kernel)} .sg.D{color:var(--heur)} .sg.F{color:var(--open)}
.tt td,.tt th{text-align:center} .tt td{font-family:var(--mono)}
.readout{display:grid;grid-template-columns:repeat(auto-fit,minmax(190px,1fr));gap:10px;margin-top:12px}
.readout div{background:var(--bg);border:1px solid var(--line);border-radius:8px;padding:8px 10px;font-size:.88rem}
.readout b{display:block;font:600 .72rem var(--body);letter-spacing:.06em;text-transform:uppercase;color:var(--muted)}
.readout .v{font-family:var(--mono);overflow-wrap:anywhere}
canvas{display:block;width:100%;background:var(--sunk);border-radius:8px}
.strip{display:grid;grid-template-columns:repeat(auto-fill,minmax(15px,1fr));gap:2px;margin:12px 0}
.strip span{height:22px;border-radius:3px;cursor:pointer;font:600 .6rem/22px var(--mono);text-align:center;color:transparent}
.strip span.H{background:var(--open)} .strip span.e{background:var(--kernel)}
.strip span.q{background:var(--sunk);border:1px dashed var(--line-strong);color:var(--fg2)}
.strip span.sel{outline:2px solid var(--fg);outline-offset:1px}
.ok{color:var(--kernel);font-weight:600} .bad{color:var(--open);font-weight:700}
.word{font-family:var(--mono);font-size:.8rem;background:var(--sunk);border-radius:8px;padding:8px 10px;overflow-wrap:anywhere;margin:8px 0}
.key{display:flex;flex-wrap:wrap;gap:14px;font-size:.86rem;color:var(--fg2)}
.key i{display:inline-block;width:12px;height:12px;border-radius:3px;vertical-align:-1px;margin-right:6px}
input[type=number]{font:inherit;width:6em;background:var(--surface);color:var(--fg);border:1px solid var(--line-strong);border-radius:8px;padding:.25em .5em}
"""

BODY = r"""<body>
<div class="wrap">
<header class="hero">
  <p class="crumb"><a href="../index.html">Busy Beaver Explorer</a> / holdouts / <a href="explainer.html">__M__</a> / the counter</p>
  <span class="eyebrow">Holdout, open</span>
  <h1>A 540-bit counter that decides on a coin flip</h1>
  <p class="machine-id">__M__</p>
  <p class="lede col">For its whole present era, this machine is a binary counter written in 3-cell blocks. Every other turn it adds 1, with a strange carry rule. When a carry finally runs off the top, at about 10<sup>99</sup> steps, the signal that leaves decides the era. A means a new era. F or D means the machine halts. Which one leaves is a fixed function g(R) of the number R of zero bits under the top. For R = 0 to 213 it halts 101 times. The real era has R = 512, and nobody has computed g(512).</p>
</header>

<section id="blocks">
  <span class="eyebrow">Bits</span>
  <h2>Three cells, one bit, three signals</h2>
  <div class="col">
  <p>Left of the growing block of ones, read the tape in 3-cell blocks: <code>011</code> is bit 0 and <code>111</code> is bit 1, with the lowest bit next to the block of ones. On each turn the head sweeps leftward into this word in state A, D or F. Each block reacts on its own, rewrites itself or not, and passes a signal on to the block on its left, or swallows it. Then the head runs back right in state E. This table is proved in Lean for every block (<code>blk_absorb</code>, <code>blk_emit</code>, <code>blk_cross</code> in <code>lean/Counter.lean</code>):</p>
  </div>
  <div class="tw"><table class="tt">
    <tr><th>block</th><th>signal A arrives</th><th>signal D arrives</th><th>signal F arrives</th></tr>
    <tr><td><code>011</code> = 0</td><td>swallowed</td><td>passes F</td><td>becomes <code>111</code>, passes A</td></tr>
    <tr><td><code>111</code> = 1</td><td>passes D</td><td>passes A</td><td>becomes <code>011</code>, passes F</td></tr>
  </table></div>
  <div class="col"><p>So F is an ordinary binary carry: it clears 1s and sets the first 0, which turns it into A. An A then walks over the run of ones above, alternating A, D, A, D. If it meets the 0 above the run as A (an even run), it is swallowed. As D (an odd run), it passes that 0 as F, which adds 1 just above it. Every other turn feeds one F into the lowest bit, so two turns make one <em>tick</em>: add 1, with an extra +1 above every odd run of ones that the carry lands under.</p></div>

  <div class="panel">
    <h3 style="margin-top:0">Try it: send one signal through a word</h3>
    <p class="small">Click a block to flip its bit. The signal enters at the right (the lowest bit) and moves left; the letter under each block is the signal it passes on.</p>
    <div class="controls"><button data-s="F" class="on">send F</button><button data-s="A">send A</button><button data-s="D">send D</button><button id="sgrand">random word</button></div>
    <div class="bits" id="sgbits"></div>
    <p class="small" id="sgstat"></p>
  </div>
</section>

<section id="ticks">
  <span class="eyebrow">Interactive</span>
  <h2>The counter, tick by tick</h2>
  <div class="col"><p>A small counter of the same kind, started at 0. Each tick feeds one F at the right. The spacetime picture below the bits has one row per tick (newest at the bottom) and shows bit values in dark and light. A blue mark shows how far each tick's signal reached. Carries that reach far back are rare: reaching bit <i>j</i> gets about &radic;5 &minus; 1 = 1.236 times rarer for each bit.</p></div>
  <div class="panel">
    <div class="controls"><label class="small" for="kbits">bits</label><input type="number" id="kbits" min="6" max="48" value="24">
      <button id="tk1">+1 tick</button><button id="tk10">+10</button><button id="tkplay">Play</button><button id="tk0">Reset to 0</button></div>
    <div class="bits" id="tkbits"></div>
    <div class="readout">
      <div><b>ticks</b><span class="v" id="tk_n"></span></div>
      <div><b>this tick's signal</b><span class="v" id="tk_s"></span></div>
      <div><b>farthest reach so far</b><span class="v" id="tk_far"></span></div>
    </div>
    <canvas id="tkst" height="220" aria-label="counter spacetime"></canvas>
  </div>
</section>

<section id="real">
  <span class="eyebrow">The machine itself</span>
  <h2>The real machine is this counter</h2>
  <div class="col"><p>At step 1,081,420 (turn 543), the 540 blocks left of the block of ones read the fixed top <code>aabbabbaabbbbaaaaaaaaaaaaaab</code> (a = 0, b = 1, written from the left) above 512 zero bits: the counter is 0 (<code>era_start</code>). From there on, <code>present_era_reach</code> and <code>present_era_halts</code> in <code>lean/Era.lean</code> say the machine follows the counter and halts exactly when a D or F overflows its top. The button runs the Turing machine itself in your browser and reads the word off the tape at every turnaround at the right end, then compares it with the bit model.</p></div>
  <div class="panel">
    <div class="controls"><button id="rmrun">Run the machine to step 1,081,420</button><button id="rmmore" disabled>Then 2,000 ticks more (about 6&middot;10<sup>7</sup> steps)</button></div>
    <p class="small" id="rmstat">Not run yet.</p>
    <div class="word" id="rmword"></div>
  </div>
</section>

<section id="eras">
  <span class="eyebrow">The left end</span>
  <h2>Eras: what happens when a carry runs off the top</h2>
  <div class="col">
  <p>When a signal leaves the top of the word, the head reaches the left end of the tape crossing the leftmost run of ones in state D or A. <code>lean/LeftEnd.lean</code> proves both cases for every run length:</p>
  <ul>
    <li><b>A leaves the top</b> (<code>left_end_even</code>): the tape grows by one cell on the left and the head turns right. The whole block of ones, N cells, becomes <code>(011)<sup>N/3</sup></code>, the zero bits of a new, much longer counter, and a new block of ones starts at length 1. That is a new <em>era</em>.</li>
    <li><b>D or F leaves the top</b> (<code>left_end_odd_halts</code>): two blank cells are read in states D and F, and F on a blank halts.</li>
  </ul>
  <p>Era changes have already happened six times, all in the first 1.1&middot;10<sup>6</sup> steps (<code>counter/early.c</code>). Each era's reserve is a third of the block of ones at the previous change:</p>
  </div>
  <div class="tw"><table><tr><th class="num">turn</th><th class="num">step</th><th class="num">block of ones N</th><th class="num">next era's zero bits &asymp; N/3</th></tr><tbody id="eratab"></tbody></table></div>
  <div class="col"><p>The present era started with 512 zero bits. It ends when a carry first gets through all 540 bits: about 1.236<sup>540</sup> &asymp; 10<sup>49</sup> ticks, about 10<sup>99</sup> steps. If it ends with A, the next era has about 10<sup>49</sup> zero bits, and the same question comes back.</p></div>
</section>

<section id="g">
  <span class="eyebrow">The strip</span>
  <h2>g(R): the same top over R zero bits</h2>
  <div class="col"><p>Put the real top over R zero bits instead of 512 and run the counter until a signal leaves the top. The outcome g(R) is exact for every R from 0 to 213 (<code>runout/gR.c</code>, which uses the periodic streams below; <code>runout/gdirect.c</code> agrees for R up to 48). Red: a halt (F leaves). Green: an era change (A leaves). Click a cell for details. The dashed cell is the real era, R = 512.</p></div>
  <div class="key"><span><i style="background:var(--open)"></i>halt (F)</span><span><i style="background:var(--kernel)"></i>era change (A)</span><span id="gcount"></span></div>
  <div class="strip" id="gstrip"></div>
  <div class="readout" id="gread"></div>
  <div class="panel">
    <h3 style="margin-top:0">Compute a toy era yourself</h3>
    <p class="small">This runs the counter tick by tick in your browser: the top over R zero bits, one F per tick, until a signal leaves the top. It takes about 1.236<sup>R+28</sup> ticks, so R up to about 40 finishes in seconds.</p>
    <div class="controls"><label class="small" for="toyR">R</label><input type="number" id="toyR" min="0" max="44" value="20"><button id="toygo">Run</button></div>
    <p class="small" id="toystat"></p>
  </div>
</section>

<section id="reach">
  <span class="eyebrow">Why 512 is out of reach</span>
  <h2>Periods that grow, and words that do not compress</h2>
  <div class="col">
  <p>The signals leaving the lowest k bits form a periodic stream: the low bits return to 0 every 2<sup>m(k)</sup> ticks, with m(k) &asymp; k/2. One period u<sub>k</sub> is obtained from u<sub>k&minus;1</sub> by one more two-state transducer, so the outcome for R needs only the start of the stream into the top. The cost is the catch. The period length |u<sub>k</sub>| grows like 1.165<sup>k</sup> (the chart, from <code>gR_results.txt</code>, log scale), and the start of the stream for R = 512 needs about 10<sup>21</sup> symbol operations. Two ways to shortcut it have been tried and fail. The words u<sub>k</sub> do not compress as a straight-line grammar. A transducer reading the tick count's binary digits (the 2-adic odometer view) needs one state per symbol of u<sub>k</sub>, so it is the same computation again (<code>runout/README.md</code>).</p>
  </div>
  <div class="panel"><canvas id="uc" height="240" aria-label="period length against R"></canvas></div>
  <p class="small col">More: <a href="explainer.html">the machine's explainer</a> (run it, space-time diagram), <a href="proof-status.html">its proof ledger</a>, and <code>holdouts/__M__/runout/README.md</code>. This page is written by <code>runout/counter_page.py</code>, which reruns the bit model for R = 0 to 30 against <code>gR_results.txt</code> before writing.</p>
</section>
</div>

<script>
"use strict";
const D=__DATA__;
const $=id=>document.getElementById(id);
const css=n=>getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const fmt=x=>String(x).replace(/\B(?=(\d{3})+(?!\d))/g,",");
// one block: [new bit, outgoing signal or null]
function blk(bit,s){if(s==="F")return bit?[0,"F"]:[1,"A"];if(s==="A")return bit?[1,"D"]:[0,null];return bit?[1,"A"]:[0,"F"];}
// a signal through bits[0..] (lowest first); returns per-bit outgoing signals and the signal leaving the top (or null)
function pass(bits,s){const out=[];let j=0;while(s&&j<bits.length){const r=blk(bits[j],s);bits[j]=r[0];out.push(r[1]);s=r[1];j++;}return {out,left:j===bits.length?s:null,reach:j};}
function bitHTML(bits,sig,cls){let h="";for(let j=bits.length-1;j>=0;j--){const b=bits[j];
  h+='<div class="bt'+(cls&&cls(j)?" "+cls(j):"")+'" data-j="'+j+'"><div class="c3"><i class="'+(b?"o":"")+'"></i><i class="o"></i><i class="o"></i></div><span class="v">'+b+'</span><span class="sg '+(sig&&sig[j]||"")+'">'+(sig&&sig[j]||"&nbsp;")+'</span></div>';}
  return h;}

// ---- one signal ----
let SG=[0,1,1,0,1,0,0,1,1,1,0,1],SGS="F";
function sgShow(){const b=SG.slice();const r=pass(b,SGS);const sig=[];r.out.forEach((s,j)=>sig[j]=s||"·");
  $("sgbits").innerHTML=bitHTML(b,sig,j=>j<r.reach?"hit":"");
  $("sgstat").innerHTML="Signal "+SGS+" in; "+(r.left?"it leaves the top as <b>"+r.left+"</b>":"swallowed at bit "+(r.reach-1))+". Blocks shown after the signal passed.";}
$("sgbits").onclick=e=>{const t=e.target.closest(".bt");if(!t)return;SG[+t.dataset.j]^=1;sgShow();};
document.querySelectorAll("button[data-s]").forEach(b=>b.onclick=()=>{SGS=b.dataset.s;document.querySelectorAll("button[data-s]").forEach(x=>x.classList.toggle("on",x===b));sgShow();});
$("sgrand").onclick=()=>{SG=SG.map(()=>Math.random()<.5?1:0);sgShow();};

// ---- tick player ----
let TK,TKH,playing=null;
function tk0(){const k=Math.max(6,Math.min(48,+$("kbits").value||24));TK={bits:new Array(k).fill(0),n:0,far:0,last:null};TKH=[];tkShow();}
function tick(){const r=pass(TK.bits,"F");TK.n++;TK.far=Math.max(TK.far,r.reach);TK.last=r;TKH.push([TK.bits.slice(),r.reach]);if(TKH.length>200)TKH.shift();
  if(r.left){stop();TK.wrapped=r.left;TK.bits.fill(0);}}
function tkShow(){const r=TK.last;const sig=[];if(r)r.out.forEach((s,j)=>sig[j]=s||"·");
  $("tkbits").innerHTML=bitHTML(TK.bits,sig,j=>r&&j<r.reach?"hit":"");
  $("tk_n").textContent=fmt(TK.n);$("tk_s").textContent=r?("reached bit "+(r.reach-1)+(r.left?", left the top as "+r.left+" (counter cleared)":"")):"none yet";
  $("tk_far").textContent="bit "+Math.max(0,TK.far-1);drawTk();}
function drawTk(){const c=$("tkst"),g=c.getContext("2d"),dp=devicePixelRatio;const w=c.width=c.clientWidth*dp,h=c.height=220*dp;g.clearRect(0,0,w,h);
  const k=TK.bits.length,cw=w/k,rh=h/200;const ink=css("--ink"),acc=css("--accent");
  TKH.forEach((row,i)=>{const y=h-(TKH.length-i)*rh;g.fillStyle=ink;for(let j=0;j<k;j++)if(row[0][j])g.fillRect(w-(j+1)*cw,y,cw-1,Math.max(1,rh));
    g.fillStyle=acc;g.fillRect(w-row[1]*cw,y,2*dp,Math.max(1,rh));});}
function stop(){if(playing){clearInterval(playing);playing=null;$("tkplay").textContent="Play";$("tkplay").classList.remove("on");}}
$("tk1").onclick=()=>{tick();tkShow();};$("tk10").onclick=()=>{for(let i=0;i<10;i++)tick();tkShow();};
$("tk0").onclick=()=>{stop();tk0();};$("kbits").onchange=()=>{stop();tk0();};
$("tkplay").onclick=()=>{if(playing){stop();return;}playing=setInterval(()=>{tick();tkShow();},60);$("tkplay").textContent="Pause";$("tkplay").classList.add("on");};

// ---- the real machine ----
const TMS="__M__";const TW=[],TMv=[],TN=[];
TMS.split("_").forEach((g,s)=>{for(let r=0;r<2;r++){const t=g.substr(3*r,3);const q=2*s+r;if(t[0]==="-"){TN[q]=-1;continue;}TW[q]=+t[0];TMv[q]=t[1]==="R"?1:-1;TN[q]=t.charCodeAt(2)-65;}});
const topBits=[...D.top].reverse().map(c=>c==="b"?1:0);
let RM=null;
function rmStep(n){const T=RM.tape;let p=RM.p,s=RM.s,lo=RM.lo,hi=RM.hi;for(let i=0;i<n;i++){const q=2*s+T[p];T[p]=TW[q];p+=TMv[q];s=TN[q];if(p<lo)lo=p;if(p>hi)hi=p;}
  RM.p=p;RM.s=s;RM.lo=lo;RM.hi=hi;RM.t+=n;}
function rmDecode(){const T=RM.tape,lo=RM.lo,w=[];for(let i=539;i>=0;i--){const x=lo+3*i;const k=T[x]*4+T[x+1]*2+T[x+2];w.push(k===3?0:k===7?1:-1);}return w;}
function wordStr(w){let s="";for(let i=w.length-1;i>=0;i--)s+=w[i]<0?"?":w[i]?"b":"a";return s;}
function same(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return false;return true;}
$("rmrun").onclick=()=>{$("rmstat").textContent="Running…";setTimeout(()=>{const t0=performance.now();
  RM={tape:new Uint8Array(1<<16),p:4096,s:0,lo:4096,hi:4096,t:0};rmStep(1081420);
  const w=rmDecode();RM.model=new Array(512).fill(0).concat(topBits);RM.ticks=0;RM.turns=0;RM.bad=0;
  const ok=same(w,RM.model)&&RM.s===2&&RM.p===RM.hi;
  $("rmstat").innerHTML="Step 1,081,420 ("+Math.round(performance.now()-t0)+" ms): head at the right end in state C. The 540 blocks read the top over 512 zero bits: "+(ok?'<span class="ok">counter = 0, as era_start says</span>':'<span class="bad">does not match</span>');
  $("rmword").textContent=wordStr(w);$("rmmore").disabled=!ok;},20);};
$("rmmore").onclick=()=>{$("rmmore").disabled=true;const goal=RM.ticks+2000;const t0=performance.now();
  function chunk(){const T=RM.tape;const end=performance.now()+40;
    while(RM.ticks<goal&&performance.now()<end){for(let i=0;i<5000;i++){const q=2*RM.s+T[RM.p];T[RM.p]=TW[q];RM.p+=TMv[q];RM.s=TN[q];if(RM.p<RM.lo)RM.lo=RM.p;if(RM.p>RM.hi)RM.hi=RM.p;RM.t++;
        if(RM.s===2&&RM.p===RM.hi){RM.turns++;const w=rmDecode();if(!same(w,RM.model)){pass(RM.model,"F");RM.ticks++;if(!same(w,RM.model)){RM.bad++;}}break;}}}
    $("rmstat").innerHTML="Step "+fmt(RM.t)+", "+fmt(RM.turns)+" turnarounds, "+fmt(RM.ticks)+" ticks of the bit model. Every word read off the tape equals the model's: "+(RM.bad?'<span class="bad">'+RM.bad+' mismatches</span>':'<span class="ok">yes</span>')+".";
    $("rmword").textContent=wordStr(rmDecode());
    if(RM.ticks<goal&&!RM.bad)setTimeout(chunk,0);else $("rmmore").disabled=false;}
  chunk();};

// ---- eras ----
$("eratab").innerHTML=D.eras.map(e=>"<tr><td class=num>"+fmt(e[0])+"</td><td class=num>"+fmt(e[1])+"</td><td class=num>"+fmt(e[2])+"</td><td class=num>"+(e[2]>=3?fmt(Math.floor(e[2]/3)):"0")+"</td></tr>").join("")+
  "<tr><td class=num>about 10<sup>49</sup></td><td class=num>about 10<sup>99</sup></td><td class=num>about 3&middot;10<sup>49</sup></td><td class=num>about 10<sup>49</sup>, if it is an era change</td></tr>";

// ---- the strip ----
function gShow(R){document.querySelectorAll("#gstrip span").forEach(s=>s.classList.toggle("sel",+s.dataset.r===R));
  if(R===512){$("gread").innerHTML="<div><b>R</b><span class=v>512 (the real era)</span></div><div><b>outcome</b><span class=v>unknown: about 10<sup>21</sup> symbol operations away</span></div><div><b>base rate</b><span class=v>101 of 214 smaller R halt (47%)</span></div>";return;}
  const r=D.g[R];$("gread").innerHTML="<div><b>R</b><span class=v>"+R+"</span></div><div><b>outcome</b><span class=v>"+(r[3]==="A"?"era change (A leaves)":"halt ("+r[3]+" leaves)")+"</span></div><div><b>period of the stream</b><span class=v>2<sup>"+r[1]+"</sup> ticks, |u| = "+fmt(r[2])+" symbols</span></div><div><b>symbols into the top before it decides</b><span class=v>"+fmt(r[4])+"</span></div>";}
$("gstrip").innerHTML=D.g.map(r=>'<span class="'+(r[3]==="A"?"e":"H")+'" data-r="'+r[0]+'" title="R = '+r[0]+'">'+r[0]+'</span>').join("")+'<span class="q" data-r="512" title="R = 512, the real era">?</span>';
$("gstrip").onclick=e=>{const s=e.target.closest("span");if(s)gShow(+s.dataset.r);};
$("gcount").textContent=D.g.filter(r=>r[3]!=="A").length+" halts in "+D.g.length;
// ---- toy eras ----
$("toygo").onclick=()=>{const R=Math.max(0,Math.min(44,+$("toyR").value|0));$("toystat").textContent="Running…";
  const bits=new Array(R).fill(0).concat(topBits);let n=0;const t0=performance.now();
  function chunk(){const end=performance.now()+40;while(performance.now()<end){for(let i=0;i<20000;i++){n++;const r=pass(bits,"F");
      if(r.left){const g=D.g[R];$("toystat").innerHTML="R = "+R+": after "+fmt(n)+" ticks ("+Math.round(performance.now()-t0)+" ms) "+r.left+" leaves the top: "+(r.left==="A"?"an era change":"a halt")+". The strip says "+(g[3]==="A"?"era change":"halt")+": "+(g[3]===r.left?'<span class="ok">agrees</span>':'<span class="bad">differs</span>')+".";gShow(R);return;}}}
    $("toystat").textContent="R = "+R+": "+fmt(n)+" ticks so far…";setTimeout(chunk,0);}
  setTimeout(chunk,10);};
// ---- period chart ----
function drawU(){const c=$("uc"),g=c.getContext("2d"),dp=devicePixelRatio;const w=c.width=c.clientWidth*dp,h=c.height=240*dp;g.clearRect(0,0,w,h);
  const ml=40*dp,mb=24*dp,mt=8*dp,mr=10*dp;const X=R=>ml+R/215*(w-ml-mr),Y=l=>h-mb-l/10*(h-mt-mb);
  g.font=(11*dp)+"px sans-serif";g.fillStyle=css("--muted");for(let e=0;e<=10;e+=2)g.fillText("10^"+e,2,Y(e)+4*dp);for(let R=0;R<=200;R+=50)g.fillText("R="+R,X(R)-10*dp,h-6*dp);
  g.strokeStyle=css("--open");g.setLineDash([4,4]);g.beginPath();g.moveTo(X(0),Y(0));g.lineTo(X(215),Y(215*Math.log10(1.165)));g.stroke();g.setLineDash([]);
  g.fillStyle=css("--accent");D.g.forEach(r=>{g.beginPath();g.arc(X(r[0]),Y(Math.log10(r[2])),2.2*dp,0,7);g.fill();});
  g.fillStyle=css("--fg2");g.fillText("|u_k| (dots, levels above 135 reuse u_135), 1.165^k (dashed)",ml+6*dp,mt+12*dp);}

sgShow();tk0();gShow(512);drawU();
addEventListener("resize",()=>{drawTk();drawU();});
</script>
</body>
</html>
"""


def main():
    g = rows()
    for R in range(31):
        sig, _ = signal_out(R)
        assert sig == g[R][3], (R, sig, g[R])
    data = {"g": g, "top": TOP, "eras": ERAS}
    page = hand_style.head(
        "The counter / " + M,
        "The six-state holdout " + M + " is a 540-bit counter in 3-cell blocks: signals A, D and F, eras at the "
        "left end, and the outcome g(R) for every reserve size R up to 213.",
        EXTRA_CSS) + BODY.replace("__M__", M).replace("__DATA__", json.dumps(data, separators=(",", ":")))
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        f.write(page)
    print(f"bit model agrees with gR_results.txt for R = 0 to 30; wrote {os.path.relpath(OUT, REPO)} ({len(page):,} bytes)")


if __name__ == "__main__":
    main()
