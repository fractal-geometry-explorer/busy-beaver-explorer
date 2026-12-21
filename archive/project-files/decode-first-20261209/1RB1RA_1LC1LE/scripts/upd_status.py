import json,sys
P='/home/user/wt/m05/holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/status.json'
d=json.load(open(P))
NEAR=sys.argv[1]   # text for the near-miss run, e.g. "1.6·10^11"
NB1=sys.argv[2]    # number of B-on-1 events
d['asof']="Status as of 9 December 2026."
d['family']="two binary counters on one tick (a doubling-period clock and a long counter), rebuilt when the long one overflows"
d['summary']=("Open; decoded. Between restructures the tape is two binary counters in four-cell digits driven by one tick: "
 "a left counter whose period doubles (the growing block) and a long right counter W that gains 2^(j-1) per period; "
 "Lean (kernel) proves the tick and the overflow-to-overflow step. A restructure comes when W overflows "
 "(steps 1.35·10^6, 1.51·10^11, 1.94·10^15, 3.36·10^23); halting needs the word 1 0 B>1, which no tick can make "
 "and which never came close in "+NEAR+" steps.")
d['intro']=[
 "Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project. This page lists what has been established about it, sorted by what each result rests on.",
 "Its run is two binary counters sharing one head. At a tick the head adds one to a long counter <code>W</code> on the right (digits <code>1111</code> and <code>1010</code>) and then to a short counter <code>L</code> on the left (digits <code>0001</code> and <code>0000</code>); when <code>L</code> is full it gains a digit, so its period doubles, and <code>W</code> gains 2<sup>j&minus;1</sup> per period. When <code>W</code> itself runs out of digits the tape is rebuilt (a restructure) and a longer epoch starts."
]
d['verdict']=[
 "<b>The question is open.</b> Lean proves no halt in the first 10<sup>7</sup> steps (<code>native_decide</code>); the C simulator finds no halt in the first 10<sup>11</sup> steps, and an exact accelerated simulator (checked against direct simulation to 1.58&middot;10<sup>11</sup>) runs to 3.36&middot;10<sup>23</sup> steps without a halt.",
 "<b>What it does.</b> Two binary counters on one tick (decoded 9 December 2026). Lean (kernel) proves one tick for any counter values with room, the overflow tick, and the macro step <code>period</code>: from one overflow to the next, <code>L</code> gains a digit and <code>W</code> gains exactly 2<sup>j&minus;1</sup>. The earlier &ldquo;change sweeping through the word&rdquo; is the highest digit of <code>W</code> a carry reaches.",
 "<b>Why it is hard.</b> The restructure that follows an overflow of <code>W</code> (at steps 1,354,998, 1.509&middot;10<sup>11</sup>, 1.944&middot;10<sup>15</sup>, 3.362&middot;10<sup>23</sup>) is not decoded: it rebuilds the tape with nested inner counters. A halt needs the head in B on a 1 with <code>1 0</code> on its left; no tick can make it, and in the first "+NEAR+" steps the head was never even in B on a 1 with a 0 on its left."
]
d['halting_odds']={
 "asof":"9 December 2026",
 "log10_p_ever":None,
 "p_ever":"small but not quantified: halting needs the word 1 0 B>1, which no tick can make (Lean) and whose weaker form 0 B>1 never occurred among "+NB1+" visits of B to a 1 in the first "+NEAR+" steps, restructures included",
 "p_hunt":"negligible: a hunt through the next restructures (at about 10^23 and beyond) has no near miss to aim at",
 "outlook":"probably-not",
 "route":"proof",
 "target":"word",
 "model":"Decoded: two binary counters on one tick; the left one's period doubles and the long counter W gains 2^(j-1) per period (Lean: tick, tick_overflow, period). Halting is possible only outside regular ticks, i.e. in the restructure after W overflows (one per epoch; epochs end near steps 1.4·10^6, 1.5·10^11, 1.9·10^15, 3.4·10^23 with j up to 14, 32, 47, 73). A random model would give each restructure some chance of writing 1 0 B>1, but the run never comes near that word: B never stands on a 1 with a 0 on its left.",
 "proof":"The near-miss count is zero, which points to a local invariant (B on a 1 always has a 1 on its left), not to luck; a closed tape language built around that invariant and the counter words, or a decoded restructure map plus the Lean tick theorems, would decide it.",
 "basis":"status claims 'One tick of the two counters' and 'From one overflow to the next' (kernel), 'The restructures' and 'No near miss of the halting word' (computed)",
 "confidence":"medium"
}
claims=d['claims']
keep=[c for c in claims if c["title"] in ("The halting configurations","The overflow configurations of the run","No halt in the first 10,000 steps","No halt in the first 10<sup>7</sup> steps","No halt in the first 10<sup>11</sup> steps","What the December screens found","Related holdouts")]
def C(level,title,text,where): return {"level":level,"title":title,"text":text,"where":where}
new=[
 C("kernel","One tick of the two counters",
   "At a tick start the head is in state A on a 1 (<code>W0</code>); on its left <code>000111</code> and the digits of <code>L</code> (<code>0001</code> = 1, <code>0000</code> = 0, least significant nearest), on its right the digits of <code>W</code> (<code>1111</code> = 1, <code>1010</code> = 0, least significant first) and obstacles <code>&lt;&gt;</code> = <code>10111110</code>. For every <code>L</code> with a zero digit and every <code>W</code> whose carry meets a zero digit, the machine reaches the next tick start with <code>L + 1</code> and <code>W + 1</code> in exactly 42 + 18&middot;(carry length in L) + 8&middot;(carry length in W) + 34&middot;(obstacles crossed) steps. When <code>L</code> is all ones (j &minus; 1 digits, then <code>11</code> and blank tape) the tick ends with j zero digits instead, in 42 + 18j + &hellip; steps, passing the configuration <code>C&gt;0 1 0 1^(4j+1) 0 W</code>.",
   "<code>w_inc</code>, <code>l_inc_succ</code>, <code>tick</code>, <code>tick_overflow</code>, <code>lean/Macro.lean</code>; segments found by <code>py/segments.py</code>"),
 C("kernel","From one overflow to the next",
   "With the counters as numbers (<code>tick2</code>: one tick is L + 1, W + 1), <code>period</code> proves the macro step of the run: from the tick start right after an overflow, with <code>L</code> = n zero digits and any <code>W</code> with room (value + 2<sup>n</sup> &lt; 2<sup>digits</sup>), the machine reaches the tick start right after the next overflow, <code>L</code> = n + 1 zero digits, and <code>W</code> has gained exactly 2<sup>n</sup>. This is why the gap between overflows doubles and the block at the left end grows by four cells.",
   "<code>tick2</code>, <code>ticks</code>, <code>period</code>, <code>lean/Period.lean</code>"),
 C("trusted","The accelerated simulator agrees with direct simulation",
   "<code>py/accel.py</code> simulates cell by cell except runs of regular ticks, which it applies with binary arithmetic and the step count of <code>tick2</code> (inner counters <code>&lt;1^s&gt;</code> in <code>W</code> are crossed with a cost found once by direct simulation). At 113 checkpoints up to step 157,688,608,909, through the restructure at 1.509&middot;10<sup>11</sup>, its whole tape, head and state are identical to direct simulation (<code>c/snaps.c</code>).",
   "<code>py/accel.py</code>, <code>c/snaps.c</code>"),
 C("trusted","The restructures",
   "An epoch ends when the carry of <code>W</code> runs past its last digit. The first epoch starts at step 830; restructures (new <code>W0</code>, left block back to <code>1^5</code>) at steps 1,525, 4,520, 166,083, 1,354,998 and 150,892,497,180 (checked by direct simulation), then 1.94395&middot;10<sup>15</sup> and 3.36186&middot;10<sup>23</sup> (accelerated simulator, not cross-checked). The epochs reached j = 3, 5, 11, 14, 32, 47 and 73; <code>W0</code> moved to cells &minus;18, &minus;31, &minus;52, &minus;97, &minus;154, &minus;283, &minus;450, &minus;743. The accelerated run was stopped at 3.36&middot;10<sup>23</sup> steps, inside the epoch with <code>W0</code> = &minus;743 at j = 60, without a halt; it slows down there because inner counters are simulated cell by cell.",
   "<code>py/accel.py</code> runs"),
 C("trusted","No near miss of the halting word",
   "The machine halts only from <code>1 0 B&gt;1</code> (B on a 1 goes left as E; E on a 0 writes 1 and goes left as F; F on a 1 halts; an E sweep always ends on a cell it has just cleared). In the first "+NEAR+" steps the head is in state B on a 1 "+NB1+" times and every time the cell on its left is a 1: not even <code>0 B&gt;1</code> occurs, in the restructures included.",
   "<code>c/near.c</code>"),
 C("heuristic","Why a halt looks unlikely",
   "No tick can halt (Lean), so a halt needs a restructure to write <code>1 0 B&gt;1</code>. Seven restructures have been run (five of them checked cell by cell) and the weaker word <code>0 B&gt;1</code> never appeared, so the risk is not a matter of chance per restructure but of a local invariant that appears to hold.",
   "the claims above"),
 C("open","The restructure, and the question itself",
   "Not known: the restructure as a map (which word <code>W</code> it writes, how long the next epoch is) and whether some restructure can write <code>1 0 B&gt;1</code>. <b>Next step (9 December 2026).</b> Look for a closed tape language around the invariant &ldquo;B on a 1 has a 1 on its left&rdquo; and the counter words, checked in Lean; or decode the restructure from the four epochs run and close the argument with the tick theorems.",
   ""),
]
d["claims"]=keep[:5]+new+keep[5:]
ex=d['explainer']
ex['lede']=("Nobody knows. Started on a blank tape, this Turing machine has run for 3.36&middot;10<sup>23</sup> steps (accelerated) without stopping. "
 "Its tape is two binary counters sharing one head: each tick adds one to both; the short one gains a digit whenever it fills up, so its period doubles, and the long one is rebuilt when it overflows. This page runs the real machine in your browser and lists what is known.")
ex['facts']=[
 {"level":"kernel","value":"tick","text":"Lean proves one tick (L + 1, W + 1) and the step from one overflow to the next."},
 {"level":"trusted","value":"3.36&middot;10<sup>23</sup>","text":"Steps run by the accelerated simulator, through seven restructures, without a halt."},
 {"level":"trusted","value":"0","text":"Times the head stood in B on a 1 with a 0 on its left (first "+NEAR+" steps)."}
]
sec={"id":"decode","eyebrow":"Macro structure","heading":"Two counters on one tick",
 "html":["<p>Stop the machine each time the head is in state A on the cell <code>W0</code> with <code>000111</code> on its left. The tape then reads</p>"
  "<pre>0^&infin; 11 [L] 000111 A&gt;1 [W] &hellip;</pre>"
  "<p>where <code>L</code> is a binary number in digits <code>0001</code> = 1 and <code>0000</code> = 0 (most significant on the left) and <code>W</code> one in digits <code>1111</code> = 1 and <code>1010</code> = 0 (least significant first), with obstacles <code>10111110</code> that a carry passes unchanged. From one such moment to the next the machine adds one to <code>W</code> and then one to <code>L</code>:</p>"
  "<table><tr><th>rule</th><th>effect</th><th>steps</th></tr>"
  "<tr><td>tick</td><td>L + 1, W + 1</td><td>42 + 18&middot;(carry in L) + 8&middot;(carry in W) + 34&middot;(obstacles crossed)</td></tr>"
  "<tr><td>overflow tick</td><td>L = 1&hellip;1 (j &minus; 1 digits) becomes 0&hellip;0 (j digits), W + 1</td><td>42 + 18j + &hellip;</td></tr>"
  "<tr><td>period</td><td>from one overflow to the next: 2<sup>j&minus;1</sup> ticks, W gains 2<sup>j&minus;1</sup></td><td></td></tr></table>"
  "<p>All three are proved in Lean by the kernel (<code>tick</code>, <code>tick_overflow</code>, <code>period</code>). The growing block at the left end is <code>L</code> at its overflow, written in unary; the change that seemed to sweep through the word on its right is the highest digit of <code>W</code> a carry reaches, one digit further each period.</p>"
  "<p>When the carry of <code>W</code> runs past its last digit the tape is rebuilt (a restructure) and a longer epoch begins: at steps 1,354,998, 1.509&middot;10<sup>11</sup>, 1.944&middot;10<sup>15</sup> and 3.362&middot;10<sup>23</sup>, after epochs that reached j = 14, 32, 47 and 73. The restructure itself is not decoded.</p>"]}
sec2={"id":"halting","eyebrow":"Halting","heading":"What a halt would need",
 "html":["<p>The only halting transition is F reading a 1. Tracing back, the head must be in B on a 1 with <code>1 0</code> on its left. No tick can do that (Lean), so only a restructure could; in the first "+NEAR+" steps, five restructures included, the head stood in B on a 1 "+NB1+" times and the cell on its left was a 1 every time. That points to a local invariant, which a closed tape language could turn into a proof that the machine never halts.</p>"]}
secs=[s for s in ex['sections'] if s['id'] not in ('family','restructure','next','decode','halting')]
ex['sections']=[sec,sec2]+secs
d['check']=[
 ". /etc/profile.d/lean.sh      # after scripts/setup-lean.sh",
 "holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/lean/check.sh",
 "python3 holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/py/segments.py",
 "python3 holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/py/accel.py 1.6e11 1e6 /tmp/dump.txt /tmp/acc.txt",
 "gcc -O3 -o near holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/c/near.c && ./near 160000000000",
 "gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB--- 100000000000 records 100000"
]
json.dump(d,open(P,'w'),indent=1,ensure_ascii=False)
open(P,'a').write('\n')
print("ok", [c['title'] for c in d['claims']])
