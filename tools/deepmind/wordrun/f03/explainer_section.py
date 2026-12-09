#!/usr/bin/env python3
"""Write the "One question for two machines" section into the status.json of both F03 machines.

The section explains halts_iff_pair (F03Pair.lean): DeepMind's word-run reduction (cryptids PR 61), shared by the two
machines, and why F0 = 0RB and F0 = 1RC give the same orbit. It embeds js/wordrun_f03.js (checked by js/check.js).
Also sets the lede, one fact tile, a verdict update and the date. Idempotent: rerun after editing, then
`python3 holdouts/build_pages.py <machine>` for each machine.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", "..", ".."))
A = "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---"
B = "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---"
PR61 = "https://github.com/google-deepmind/cryptids/pull/61"
BUSYCOQ_FILE = "https://github.com/ccz181078/busycoq/blob/BB6/verify/Eqv_SOC23PairsShort.v"
BUSYCOQ_COMMIT = "https://github.com/ccz181078/busycoq/commit/20f59334d93f682ee02771ae2605949a3a9b5372"
SRC = "https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/main/tools/deepmind/wordrun/f03"
ASOF = "Status as of 5 December 2026."
MARK = "<b>Update, 5 December.</b> Lean proves"


def port_js():
    with open(os.path.join(HERE, "js", "wordrun_f03.js")) as f:
        lines = [l for l in f.read().split("\n") if not l.startswith("if(typeof module")]
    return "\n".join(lines)


def link(m):
    return f'<a href="../{m}/explainer.html">{m}</a>'


def section(me, other):
    f0, f0o = me[-6:-3], other[-6:-3]
    ab = "A" if me == A else "B"
    html = [
        f"<p><b>This machine halts if and only if {link(other)} halts.</b> The two tables differ in one transition"
        f" only: F0 is <code>{f0}</code> here and <code>{f0o}</code> there. Lean proves that the two halting questions"
        f" are one question (<code>halts_iff_pair</code>, checked by Lean's kernel on DeepMind's library with"
        " Mathlib, standard axioms only). Neither question is answered yet. Whatever is proved about one machine"
        " (that it halts, or that it never does) now holds for the other. The same equivalence is also proved in"
        " Rocq for the busycoq library (theorem <code>F03.eqv</code> in"
        " <code>verify/Eqv_F03.v</code>, submitted as busycoq PR 131). The maintainer merged a much shorter version into"
        " busycoq BB6 on 9 December 2026: the pair follows the same shift-overflow counter model as the pair"
        " 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB--- / 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---, so one file proves both"
        f" (<code>SOC23Pairs.eqv_131</code> in <a href=\"{BUSYCOQ_FILE}\"><code>verify/Eqv_SOC23PairsShort.v</code></a>,"
        f" commit <a href=\"{BUSYCOQ_COMMIT}\">20f5933</a>).</p>",

        "<p><b>A reduction by Google DeepMind.</b> The proof does not use the word-and-counter description above. It"
        f' reuses a reduction published by Google DeepMind in their <a href="{PR61}">cryptids repository, PR 61</a>'
        " (merged 4 December 2026), which proves for 23 holdouts that each is a <em>word-run cryptid</em>. It reads"
        " the tape as two stacks of short words, each repeated a number of times (a <em>run</em>). Left of the head"
        " the words are <code>1</code> and <code>10</code>, which spell the word of blocks of 1s. Right of"
        " the head they are <code>001</code>, <code>00</code>, <code>01</code>, <code>011</code> and"
        " <code>0011</code>, which make the counter. A state of this reduced system is a <em>mode</em> (the"
        " machine state and where the head is: B, E or F on the first cell of the right part, or C on the last cell"
        " of the left part) and the two stacks. A function <code>stepMacro</code> takes a state to the next one, or answers"
        " <code>none</code>.</p>",

        "<p>For each machine, DeepMind's file proves three things: from the blank tape the machine reaches the"
        " start state <code>s0</code> after 59 steps; from a state that satisfies their invariant"
        " <code>ValidState</code>, the next state is valid too and the machine reaches it in at least one step;"
        " and when <code>stepMacro</code> answers <code>none</code>, the machine halts within 32 steps. So the"
        " machine halts exactly when the orbit of <code>s0</code> reaches <code>none</code>.</p>",

        "<p><b>Why the two machines share one orbit.</b> The two proof files define the modes, the words, the"
        " invariant, <code>s0</code> and <code>stepMacro</code> with the same text. The table appears only in the"
        " proofs that the machine really takes each macro step, and only one of those passes through F0: the step"
        " from mode FR, where the head is in state F on a 0. There the invariant guarantees that the next cell is a"
        " 0 too. With F0&nbsp;=&nbsp;<code>0RB</code> the machine writes 0 and moves right in state B. With"
        " F0&nbsp;=&nbsp;<code>1RC</code> it writes a 1 and moves right in state C, C reads that second 0 and turns"
        " back as D (C0&nbsp;=&nbsp;<code>0LD</code>), and D erases the 1 and moves right in state B"
        " (D1&nbsp;=&nbsp;<code>0RB</code>). Two steps later the tape, the head and the state are the same. In the"
        " proofs this step takes 6 machine steps in one file and 8 in the other; nothing else differs. Step through"
        " it below, and set the next cell to 1 to see why the context matters: then C reads a 1, and the two"
        " machines part ways.</p>",

        '<div class="panel" id="wrDet"><div class="controls">'
        '<button id="wrDetBack" type="button">&larr;</button>'
        '<button id="wrDetNext" class="primary" type="button">Step</button>'
        '<button id="wrDetAll" type="button">All 8 steps</button>'
        '<label class="small"><input type="checkbox" id="wrDetOne"> cell after the head is 1 (outside the invariant)</label>'
        "</div>"
        '<div class="cap">Both machines from the same tape, head in state F reading 0 (the moment of mode FR). A row'
        " is marked when the 1RC machine is in exactly the configuration the 0RB machine had two steps earlier.</div>"
        '<div style="overflow-x:auto"><table class="tbl" id="wrDetTbl"></table></div></div>',

        "<p>The last piece is short and general, and was written here: a machine with such a valid orbit halts"
        " exactly when the orbit reaches <code>none</code> (<code>isHalt_iff_orbit_none</code>). It is applied to"
        " both machines with the same orbit, and the two statements are joined into <code>halts_iff_pair</code>.</p>",

        "<p><b>The shared orbit.</b> Below, DeepMind's <code>stepMacro</code> runs in your browser (a JavaScript"
        " port; it reproduces the 27 orbit checkpoints stated in the proof file, and both machines, run cell by cell"
        " from the blank tape, pass through its first 400 states in order). Mode FR, the only place where the two"
        " machines differ, is rare: it comes up at the F events of the previous section, 4 times in the first"
        " 2,000,000 macro steps. At each one the 1RC machine takes 2 steps more; otherwise the two runs are the"
        " same transitions.</p>",

        '<div class="panel" id="wrOrb"><div class="controls">'
        '<button id="wrOrbBack" type="button">Restart</button>'
        '<button id="wrOrb1" class="primary" type="button">+1 macro step</button>'
        '<button id="wrOrb100" type="button">+100</button>'
        '<button id="wrOrb10k" type="button">+10,000</button>'
        '<button id="wrOrbFR" type="button">To the next mode FR</button>'
        '<span class="small" id="wrOrbInfo"></span></div>'
        '<div class="cap">The tape of the current state, one square per cell (dark = 1), colored by the word it'
        ' belongs to; the head is marked with its state. Left: <span style="background:#c9d7f2;padding:0 3px">1</span>'
        ' and <span style="background:#e9eef7;padding:0 3px">10</span>. Right: <span style="background:#f2c46b;padding:0 3px">001</span>'
        ' <span style="background:#f5e2b8;padding:0 3px">00</span> <span style="background:#9fd3b5;padding:0 3px">01</span>'
        ' <span style="background:#d9a6c8;padding:0 3px">011</span> <span style="background:#b7a6d9;padding:0 3px">0011</span>.</div>'
        '<div id="wrOrbTape" style="display:flex;flex-wrap:wrap;gap:1px;margin:8px 0"></div>'
        '<div class="log" id="wrOrbStacks" style="font-family:var(--mono);font-size:12px;word-break:break-all"></div></div>',

        "<p><b>What is left.</b> Does the orbit ever reach <code>none</code>? It ran for 53 million macro steps here"
        " without doing so (<code>tools/deepmind/wordrun/README.md</code>). DeepMind's invariant cannot settle it"
        " alone: among 12,396 valid states made by perturbing states of the orbit, 505 halt at the next step. A"
        " proof that these machines never halt needs a finer invariant, and the same proof would then serve"
        f' both. Files: <a href="{SRC}"><code>tools/deepmind/wordrun/f03/</code></a>.</p>',

        "<script>\n(function(){\n" + port_js() + "\n"
        + DET_JS.replace("__AB__", ab) + ORB_JS + "\n})();\n</script>",
    ]
    return {"id": "pair", "eyebrow": "Proved in Lean", "heading": "One question for two machines", "html": html}


DET_JS = r"""
const MA='1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---', MB='1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---';
function tab(t){const T={};t.split('_').forEach((tr,i)=>{for(const b of[0,1]){const x=tr.slice(3*b,3*b+3);T[i*2+b]=x[2]==='-'?null:[+x[0],x[1]==='R'?1:-1,x.charCodeAt(2)-65];}});return T;}
function runDet(m,one){
  const T=tab(m); const tape=[1,1,0,1,0, 0, one?1:0, 1,1,0,1]; let h=5,q=5; const out=[];
  for(let s=0;s<=8;s++){
    out.push({tape:tape.slice(),h,q});
    const a=T[q*2+tape[h]]; if(!a){ out[out.length-1].halt=true; break; }
    tape[h]=a[0]; h+=a[1]; q=a[2];
    if(h<0){ tape.unshift(0); h=0; } if(h>=tape.length) tape.push(0);
  }
  return out;
}
let detN=0;
function cfgHtml(c){ return c.tape.map((v,i)=>i===c.h?'<b style="color:var(--head)">'+'ABCDEF'[c.q]+'&gt;'+v+'</b>':String(v)).join(' ')+(c.halt?' (halts)':''); }
const same=(x,y)=>x&&y&&x.h===y.h&&x.q===y.q&&x.tape.join('')===y.tape.join('');
function drawDet(){
  const one=document.getElementById('wrDetOne').checked, ra=runDet(MA,one), rb=runDet(MB,one);
  let s='<thead><tr><th>step</th><th>F0 = 0RB'+('__AB__'==='A'?' (this machine)':'')+'</th><th>F0 = 1RC'+('__AB__'==='B'?' (this machine)':'')+'</th><th></th></tr></thead><tbody>';
  for(let i=0;i<=detN;i++){
    const a=ra[i], b=rb[i], m=i>=2&&same(b,ra[i-2]);
    s+='<tr'+(m?' style="background:var(--kernel-bg)"':'')+'><td>'+i+'</td><td><code>'+(a?cfgHtml(a):'')+'</code></td><td><code>'+(b?cfgHtml(b):'')+'</code></td><td class="small">'+(m?'= 0RB at step '+(i-2):'')+'</td></tr>';
  }
  document.getElementById('wrDetTbl').innerHTML=s+'</tbody>';
}
document.getElementById('wrDetNext').onclick=()=>{ detN=Math.min(8,detN+1); drawDet(); };
document.getElementById('wrDetBack').onclick=()=>{ detN=Math.max(0,detN-1); drawDet(); };
document.getElementById('wrDetAll').onclick=()=>{ detN=8; drawDet(); };
document.getElementById('wrDetOne').onchange=drawDet;
drawDet();
"""

ORB_JS = r"""
const COL={O1:'#c9d7f2',O01:'#e9eef7',W001:'#f2c46b',Z00:'#f5e2b8',W01:'#9fd3b5',D011:'#d9a6c8',D0011:'#b7a6d9'};
const NM={O1:'1',O01:'10',W001:'001',Z00:'00',W01:'01',D011:'011',D0011:'0011'};
const HD={BR:'B',CL:'C',ER:'E',FR:'F'};
let st, n, fr, dead;
function reset(){ st=S0; n=0; fr=0; dead=false; }
function adv(k, stopFR){
  for(let i=0;i<k && !dead;i++){
    const nx=stepMacro(st); if(!nx){ dead=true; break; }
    st=nx; n++; if(st.m==='FR'){ fr++; if(stopFR) break; }
  }
}
function runs(fr0, R){ return fr0.map(([t,d])=>{ const c=R?(SR[t]*d+1):(d+1); return NM[t]+(c>1?'<sup>'+c+'</sup>':''); }); }
function drawOrb(){
  const cells=[];
  const L=st.L.slice().reverse();
  for(const [t,d] of L) for(let i=0;i<=d;i++) for(const v of WL[t].slice().reverse()) cells.push([v,t]);
  const hl=cells.length;
  for(const [t,d] of st.R) for(let i=0;i<SR[t]*d+1;i++) for(const v of WR[t]) cells.push([v,t]);
  const head=st.m==='CL'?hl-1:hl, MAX=700, lo=Math.max(0,cells.length>MAX?head-MAX/2:0);
  let s='';
  if(head===cells.length) cells.push([0,null]);
  cells.slice(lo,lo+MAX).forEach(([v,t],j)=>{ const i=lo+j, isH=i===head;
    s+='<span title="'+(t?NM[t]:'blank')+'" style="width:10px;height:'+(isH?24:18)+'px;display:inline-block;background:'+(t?COL[t]:'var(--sunk)')
      +';box-shadow:inset 0 '+(v?'-9px 0 var(--ink)':'0 0 transparent')+(isH?';outline:2px solid var(--head)':'')+'"></span>';
    if(isH) s+='<span style="font:11px var(--mono);color:var(--head);align-self:flex-end">'+HD[st.m]+'</span>'; });
  document.getElementById('wrOrbTape').innerHTML=s;
  document.getElementById('wrOrbStacks').innerHTML='left (as on the tape): '+runs(L,false).join(' ')+'<br>right: '+runs(st.R,true).join(' ');
  document.getElementById('wrOrbInfo').innerHTML='macro step '+n.toLocaleString('en-US')+' &middot; mode '+st.m
    +' &middot; mode FR so far: '+fr+' &middot; '+(cells.length)+' cells'+(dead?' &middot; <b>none: the machines halt</b>':'');
}
const busy=f=>()=>{ f(); drawOrb(); };
document.getElementById('wrOrbBack').onclick=busy(reset);
document.getElementById('wrOrb1').onclick=busy(()=>adv(1));
document.getElementById('wrOrb100').onclick=busy(()=>adv(100));
document.getElementById('wrOrb10k').onclick=busy(()=>adv(10000));
document.getElementById('wrOrbFR').onclick=busy(()=>adv(2000000,true));
reset(); drawOrb();
"""


def update(me, other):
    p = os.path.join(ROOT, "holdouts", me, "status.json")
    with open(p) as f:
        d = json.load(f)
    e = d["explainer"]
    secs = [s for s in e["sections"] if s["id"] != "pair"]
    k = next((i for i, s in enumerate(secs) if s["id"] == "related-machines"), len(secs))
    secs.insert(k, section(me, other))
    e["sections"] = secs
    lede_add = (f" Lean also proves that it halts if and only if its twin {other} halts, which differs only in F0:"
                " the two machines share one reduced system, found by Google DeepMind.")
    base = e["lede"].split(" Lean also proves that it halts if and only if")[0]
    e["lede"] = base + lede_add
    fact = {"level": "kernel", "value": "halts iff twin",
            "text": f"Halts exactly when {other} halts: one orbit decides both."}
    e["facts"] = [x for x in e["facts"] if x.get("value") != "halts iff twin"] + [fact]
    v = d["verdict"][0].split(" " + MARK)[0]
    d["verdict"][0] = (v + " " + MARK + f" that this machine halts if and only if {other} halts"
                       " (<code>halts_iff_pair</code>): DeepMind's word-run reduction (cryptids PR 61) is the same"
                       " for both, and the one transition where they differ, F0, is only read where both reach the"
                       " same configuration. Both are still open, now as one question.")
    d["asof"] = ASOF
    chk = "node tools/deepmind/wordrun/f03/js/check.js   # the JavaScript port of stepMacro on the explainer page"
    if chk not in d["check"]:
        d["check"].append(chk)
    with open(p, "w") as f:
        json.dump(d, f, indent=1, ensure_ascii=False)
        f.write("\n")


if __name__ == "__main__":
    update(A, B)
    update(B, A)
