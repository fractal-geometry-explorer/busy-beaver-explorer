#!/usr/bin/env python3
"""Apply the F02-2 write-up (visit law in two forms, halting proof) to 60498 and 32161 (idempotent).
usage: apply_t16.py MINUTES   (how long check_halt.sh took)"""
import json, sys
H='/home/user/busy-beaver-explorer/holdouts'
A='1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---'; Bm='1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---'
REF='1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---'
MIN=sys.argv[1]
M={A:dict(id=60498,ns='H60498',twin=Bm,full=True), Bm:dict(id=32161,ns='H32161',twin=A,full=False)}
BEGIN='<!-- F02-halt:begin -->'; END='<!-- F02-halt:end -->'
for m,d in M.items():
    sh='.' if d['full'] else f'../{A}/lean'
    if d['full']:
        wmd=("In this machine both forms obey the same rules (`W_0`, `W_100`, `W_110`, `W_1010`, `W_1011_halts`), so the\n"
             "guard of the abstract law below is not needed here; it is there for the twin machine.")
        whtml="In this machine both forms obey the same rules."
    else:
        wmd=("In this machine form W obeys the rules for `0`, `100`, `1010` and `1011` (`W_0`, `W_100`, `W_1010`, `W_1011_halts`)\n"
             "but not the one for `110`: `W` turns `1100 s` into `1010 v(s)` (`W_1100`), and `1101`, `111` have no rule of this\n"
             "shape. The first nested visit of the `1010` rule is a W visit, so the law below is only claimed when the\n"
             "stream behind a `1010` block does not start with `11`. Lean proves that this never matters after the\n"
             "first two visits to a stream (`av2_guard`), and the checker tests it wherever it applies the rule.")
        whtml=("In this machine form W obeys the rules for <code>0</code>, <code>100</code>, <code>1010</code> and <code>1011</code> but not the one for <code>110</code>, so the <code>1010</code> rule is only used when the stream behind the block does not start with <code>11</code>. Lean proves that this can only matter in the first two visits to a stream, and the checker tests it every time.")
    md=f"""{BEGIN}
## It halts: the visit law and a verified checker (F02, 13 November 2026)

**Theorem `halts_from_blank` (`lean/Halt.lean`): the machine halts from blank tape.** Everything is checked by the
Lean kernel except the evaluation of a checker that is itself proved correct; that evaluation is by `native_decide`
(compiled code, so the theorem also depends on eleven `native_decide` axioms, one per evaluation). The number of steps is not computed;
it is astronomically large (the halt is in round 161,211, and the number of visits in a round grows exponentially with the round).

**The visit law (kernel), `lean/Visit.lean`.** A *visit*: the head stands on a 0 (the lead cell) with a 0 on its left
and a stream `s` on its right, in state C (form `V`) or in state F (form `W`); it comes back in state A two cells
further left, both 0s restored and `s` rewritten to `v(s)`. For every stream `s` and every tape to the left:

| stream | after the visit | theorem (form V) |
|---|---|---|
| `0 s` | `1 s` | `V_0` |
| `100 s` | `000 v(s)` | `V_100` |
| `110 s` | `000 v(s)` | `V_110` |
| `1010 s` | `1010 v(v(s))`, the first nested visit in form W | `V_1010` |
| `1011 s` | the machine halts | `V_1011_halts` |

{wmd}
If a nested visit halts, so does the visit around it (`V_100_halts_1`, `V_1010_halts_1`, `V_1010_halts_2`, ...).
The run is a sequence of rounds (`start`, `round`, `round_halts`): after 6 steps the tape is `0^inf A> 1 0 0 S_1`
with `S_1 = 1 0^inf`, and a round turns `0^inf A> 1 0 0 S` into `0^inf A> 1 0 0 S'` with `S' = v(1 0 S)` (a V visit).

**The abstract system (kernel), `{sh}/VisitLaw.lean`.** The four rewriting rules and the halting pattern as
inductive relations `AV`, `AH` on streams, with no machine in them; the `1010` rule carries the guard "the stream
behind does not start with `11`". `Law` lists what a machine's `V` and `W` must satisfy; `Law.av`, `Law.ah` turn
abstract visits into machine visits. Count laws: under n visits `000 r` and `100 r` are binary digits that pass
every second visit on (`law_Z`, `law_H`, `law_G`), `1010 r` passes 2n visits on (`vs_L`), and the same for "one
of the first n visits halts" (`hvs_Z`, `hvs_H`, `hvs_G`, `hvs_L`, `hvs_X`).

**The checker (kernel), `{sh}/VisitCheck.lean`.** `scan` carries a count of visits through a finite word in one
pass; the count is kept as a pair e, c that stands for 2^e - c, so astronomically many visits cost one step per cell.
`scan_sound`, `hscan_sound`: what it returns is what the abstract system does. `check k w`: run k rounds from the
word w, then find a halting visit in the next round. `lean/Law.lean`: this machine satisfies `Law`, and
`halts_of_check_blank : check k [true] = true -> HaltsFromBlank` (axioms: the three standard ones).

**The evaluation (native), `{sh}/VisitRun.lean`.** `check_run : check 161210 [true] = true`: rounds 1 to 161,210
use the four rewriting rules only and round 161,211 meets `1011`. The run is cut into ten segments
(`{sh}/VisitSeg1.lean` to `VisitSeg10.lean`), each "k rounds take the word after a rounds to the word after b
rounds" by `native_decide`, chained by `iter_add` (`{sh}/VisitSeg.lean`, kernel); the words at the boundaries
(up to a million cells) are written as numbers in `{sh}/VisitW*.lean`. The last word has 1,001,253 cells.
`lean/check_halt.sh` compiles the checker to native code and checks everything; the segments took 10 to 30
minutes each, about {MIN} hours of computing in all. Each segment was checked once (13 and 14 November 2026);
`check_halt.sh` as a whole has not been run from start to end in one go.

**The same law as the machines of busycoq PR59.** `{REF}` and its two relatives obey
this law with one form of visit (entered one cell further left), and PR59 proves in Rocq that they halt in round
161,211. The Lean proof here does not use PR59; that both land on the same round is a cross-check (as is our C
simulator `../1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/c/vis.c`, which halts in that round on the PR59 machine).
The twin `{d['twin']}` halts in the same round by the same checker run; that is a
separate theorem about a different table, not a consequence of this one.

Tools: `{'py' if d['full'] else '../'+A+'/py'}/visit2.py MACHINE NAMESPACE OUT` writes `lean/Visit.lean` by symbolic execution of the table.
`{sh}/VisitGen.lean` (run with the compiled checker) writes the word after k more rounds; `visit_chain.sh` and
`visit_segments.py` next to `visit2.py` produced the boundary words and the segment files (they carry the paths of the
machine they were run on).
{END}
"""
    p=f'{H}/{m}/README.md'; s=open(p).read()
    if BEGIN in s: s=s[:s.index(BEGIN)]+md.rstrip('\n')+s[s.index(END)+len(END):]
    else:
        i=s.index('\n## What it does'); j=s.index('\n## ',i+5)
        s=s[:j+1]+md+'\n'+s[j+1:]
    s=s.replace(f"bbchallenge id {d['id']}. One of the six-state holdouts whose halting from blank tape is open (group G11).",
                f"bbchallenge id {d['id']}. A six-state bbchallenge holdout (group G11). **It halts from blank tape**: Lean theorem `halts_from_blank` (kernel, plus `native_decide` for the run of a verified checker), see \"It halts\" below.")
    i=s.index('\n## Status\n'); j=s.index('\n## ',i+5)
    s=s[:i]+("\n## Status\n\n**Halts** (Lean, level native): `halts_from_blank` in `lean/Halt.lean`, by the visit law and a verified checker (see "
             "\"It halts\" above). Kernel only: the visit law in two forms (`lean/Visit.lean`), the abstract system and the checker with "
             "its correctness proof, and `halts_of_check_blank` (`lean/Law.lean`). Older results, all kernel: the halting "
             "configurations and 10^4 steps (`lean/Blank.lean`), the sweeps (`lean/Rules.lean`), the left-and-right increments (`lean/Events.lean`). "
             "The sections below on counters and junk are the earlier description of the same run and are kept for the record.\n")+s[j:]
    if '\n## Next steps\n' in s:
        i=s.index('\n## Next steps\n'); j=s.index('\n## ',i+5)
        s=s[:i]+("\n## Next steps\n\nNone needed for the halting question. Open ends: the number of steps to the halt (the checker does not count them), and a "
                 "proof of the evaluation inside the kernel (it is about 10^11 list operations, too many for kernel reduction).\n")+s[j:]
    open(p,'w').write(s)
    st=json.load(open(f'{H}/{m}/status.json'))
    st['asof']='Status as of 13 November 2026.'
    st['decision']='halting'
    st['title']=st['title']; st['description']=f"Proof status of the six-state BB(6) holdout {m}: it halts (Lean)."
    st['intro']=["This six-state machine is on the bbchallenge list of holdouts. This page lists what has been established about it, sorted by what each result rests on. The headline: it halts from blank tape, proved in Lean."]
    T=["The visit law, in two forms","The abstract visit law and its count laws","A checker for the visit law, proved correct","If the checker accepts, the machine halts","The machine halts from blank tape","The same round as the PR59 machines"]
    st['claims']=[c for c in st['claims'] if c['title'] not in T]
    wtxt=("Both forms obey the same rules." if d['full'] else "Form W obeys the rules for <code>0</code>, <code>100</code>, <code>1010</code>, <code>1011</code>; it has no such rule for <code>110</code> (<code>W_1100</code>: <code>1100 s &rarr; 1010 v(s)</code>).")
    new=[{"level":"kernel","title":T[0],
          "text":f"A visit (the head on a 0 with a 0 on its left and a stream s on its right, in state C or F; it returns in state A two cells further left) rewrites the stream by <code>0 s &rarr; 1 s</code>, <code>100 s &rarr; 000 v(s)</code>, <code>110 s &rarr; 000 v(s)</code>, <code>1010 s &rarr; 1010 v(v(s))</code>, and halts the machine on <code>1011 s</code>; for every stream and every left tape. {wtxt} The run is a sequence of rounds <code>0^inf A&gt; 1 0 0 S &rarr; 0^inf A&gt; 1 0 0 v(1 0 S)</code>, starting after 6 steps with S = <code>1 0^inf</code>.",
          "where":"<code>V_0</code>, <code>V_100</code>, <code>V_110</code>, <code>V_1010</code>, <code>V_1011_halts</code>, <code>W_*</code>, <code>round</code>, <code>round_halts</code>, <code>start</code>, <code>lean/Visit.lean</code> (generated by <code>py/visit2.py</code>)"},
         {"level":"kernel","title":T[1],
          "text":"The four rules and the halting pattern as inductive relations on streams, with no machine in them; the <code>1010</code> rule is guarded (the stream behind must not start with <code>11</code>), and after two visits a stream never starts with <code>11</code>. Under n visits, <code>000 r</code> and <code>100 r</code> are binary digits that pass every second visit on, and <code>1010 r</code> passes 2n visits on; likewise for \"one of the first n visits halts\".",
          "where":"<code>AV</code>, <code>AH</code>, <code>Law.av</code>, <code>Law.ah</code>, <code>av2_guard</code>, <code>law_Z</code>, <code>law_H</code>, <code>law_G</code>, <code>vs_L</code>, <code>hvs_*</code>, <code>VisitLaw.lean</code>"},
         {"level":"kernel","title":T[2],
          "text":"<code>scan</code> carries a count of visits, kept as the pair e, c for 2<sup>e</sup> &minus; c, through a finite word in one pass; <code>hscan</code> looks for a halting visit. Both are proved against the abstract system.",
          "where":"<code>scan_sound</code>, <code>hscan_sound</code>, <code>round_sound</code>, <code>VisitCheck.lean</code>"},
         {"level":"kernel","title":T[3],
          "text":"This machine satisfies the law, so for every k: if the checker runs k rounds from the word <code>1</code> and then finds a halting visit in the next round, the machine halts from blank tape. Axioms: <code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>.",
          "where":"<code>law</code>, <code>halts_of_check_blank</code>, <code>lean/Law.lean</code>; <code>halts_of_check</code>, <code>VisitCheck.lean</code>"},
         {"level":"native","title":T[4],
          "text":f"<code>check 161210 [true] = true</code>: rounds 1 to 161,210 use the four rewriting rules only, round 161,211 meets <code>1011</code>. Evaluated with the checker compiled to native code, in ten segments chained by a kernel-checked lemma (about {MIN} hours of computing in all; the word grows to 1,001,253 cells). With the claim above: the machine halts. Besides the three standard axioms the theorem depends on eleven <code>native_decide</code> axioms, one per evaluation (trust in the Lean compiler). The number of steps is not computed.",
          "where":"<code>halts_from_blank</code>, <code>lean/Halt.lean</code>; <code>check_run</code>, <code>VisitRun.lean</code>, <code>VisitSeg1.lean</code> to <code>VisitSeg10.lean</code>; run with <code>lean/check_halt.sh</code>"},
         {"level":"trusted","title":T[5],
          "text":f"The three machines of busycoq PR59 (<code>{REF}</code> and two relatives) obey the same law with one form of visit, and PR59 proves in Rocq that they halt in round 161,211. The proof here does not use PR59; our C simulator of the law (<code>vis.c</code>) also halts in that round on the PR59 machine. The twin <code>{d['twin']}</code> has its own theorem: machines with related tables are not claimed to halt together.",
          "where":"busycoq PR59; <code>holdouts/1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/c/vis.c</code>"}]
    lk=max(i for i,c in enumerate(st['claims']) if c['level'] in ('kernel','native'))
    st['claims'][lk+1:lk+1]=new[:5]
    lt=max(i for i,c in enumerate(st['claims']) if c['level']=='trusted' and c['title']!='Related holdouts')
    st['claims'].insert(lt+1,new[5])
    st['verdict']=["<b>It halts</b>, proved in Lean (theorem <code>halts_from_blank</code>). The machine is a small rewriting system on the right half of its tape (the <em>visit law</em>, kernel-checked): blocks <code>000</code>/<code>100</code> are binary digits, blocks <code>1010</code> double the visits passing through, and a visit that meets <code>1011</code> halts. A checker for this system, proved correct in the kernel, finds that rounds 1 to 161,210 only rewrite and that round 161,211 meets <code>1011</code>; that evaluation is by <code>native_decide</code> (compiled code), in ten segments."]
    st['summary']="Halts (Lean, with native_decide for the evaluation of a verified checker): a rewriting system on streams (visit law, kernel-checked) whose round 161,211 meets the halting block 1011; the same law and round as the busycoq PR59 machines, proved here independently."
    st['family']='PR59 visit law, entered one cell further right in two forms (halts on 1011 in round 161,211)'
    ex=st['explainer']
    ex['sections']=[x for x in ex['sections'] if x.get('id') not in ('visitlaw','haltproof')]
    ex['sections'][0:0]=[{"id":"visitlaw","eyebrow":"The whole machine in a few rules","heading":"The visit law",
      "html":["<p>Forget the states for a moment. Call everything from some cell to the right a <em>stream</em>. Whenever the head stands on a 0 with another 0 behind it and a stream in front, in state C or F, it comes back out in state A two cells further left, and the only thing that has changed is the stream. That excursion is a <em>visit</em>, and what it does depends only on how the stream begins:</p>",
              "<div style=\"overflow-x:auto\"><table class=\"tbl\"><thead><tr><th>the stream begins</th><th>after the visit</th><th>Lean</th></tr></thead><tbody><tr><td><code>0 s</code></td><td><code>1 s</code></td><td><code>V_0</code></td></tr><tr><td><code>100 s</code></td><td><code>000</code> then one visit to <code>s</code></td><td><code>V_100</code></td></tr><tr><td><code>110 s</code></td><td><code>000</code> then one visit to <code>s</code></td><td><code>V_110</code></td></tr><tr><td><code>1010 s</code></td><td><code>1010</code> then two visits to <code>s</code></td><td><code>V_1010</code></td></tr><tr><td><code>1011 s</code></td><td>the machine halts</td><td><code>V_1011_halts</code></td></tr></tbody></table></div>",
              f"<p>So a block <code>000</code>/<code>100</code> is a binary digit: it passes every second visit on. A block <code>1010</code> is a doubler: it passes every visit on twice. A block <code>1011</code> is a trap. {whtml}</p>",
              "<p>The run from blank tape is a sequence of <em>rounds</em>: the tape is <code>0<sup>&infin;</sup> A&gt; 1 0 0 S</code>, and one round puts <code>1 0</code> in front of S and makes one visit. After k rounds S begins with about k/2 doublers, so about 2<sup>k/2</sup> visits reach the word behind them, where the digits count them down again. Nothing in the first 161,210 rounds ever produces <code>1011</code>.</p>"]},
     {"id":"haltproof","eyebrow":"Why we are sure","heading":"A checker that Lean has proved correct",
      "html":["<p>Round 161,211 cannot be watched step by step: a single round near the end makes astronomically many visits (more than 2<sup>1000</sup>). But a count of visits can be carried through the word in one pass. Through a doubler the count doubles; through a digit it halves, and the digit ends up as the count's parity. Keeping the count as a pair e, c that stands for 2<sup>e</sup> &minus; c makes every such step a few small-number operations.</p>",
              "<p>That pass is a 20-line program, <code>scan</code>. Lean's kernel checks a proof that whatever <code>scan</code> returns is what the rewriting rules give, and that the rewriting rules are what the machine does. What is left is to <em>run</em> the program for 161,210 rounds and see it report a visit to <code>1011</code> in the next one. That run is about 10<sup>11</sup> list operations, too many for the kernel, so Lean compiles the program and trusts the result of the evaluation (<code>native_decide</code>). It is done in ten segments, so that each can be checked on its own.</p>",
              f"<p><b>The same round as three sister machines.</b> The machines that busycoq PR59 proves to halt (in Rocq) obey the same law and halt in the same round, 161,211. The proof here is independent of PR59, which makes the agreement a useful cross-check. The twin machine <code>{d['twin']}</code> has its own Lean theorem.</p>"]}]
    ex['lede']="Yes, it halts, and Lean has checked the proof. Behind two counters ticking together this machine is a small rewriting system: blocks <code>000</code>/<code>100</code> that act as binary digits, blocks <code>1010</code> that double the visits passing through, and a block <code>1011</code> that stops the machine. For 161,210 rounds the trap never forms; in round 161,211 it does. Nobody could watch that happen: the number of steps is far beyond any direct simulation."
    ex['facts']=[{"level":"native","value":"halts","text":"<code>halts_from_blank</code>, proved in Lean (kernel + <code>native_decide</code> for the checker run)."},
                 {"level":"kernel","value":"Visit law","text":"The machine as a rewriting system on streams; the checker and its correctness proof."},
                 {"level":"native","value":"round 161,211","text":"The first round in which a visit meets <code>1011</code>."}]
    chk=[c for c in st['check'] if 'visit2' not in c and 'check_halt' not in c]
    chk+=[f"python3 holdouts/{A}/py/visit2.py {m} {d['ns']} /dev/stdout 2>/dev/null | diff - holdouts/{m}/lean/Visit.lean",
          f"holdouts/{m}/lean/check_halt.sh   # the halting theorem: compiles the checker, then ten native_decide segments, about {MIN} hours"]
    st['check']=chk
    json.dump(st,open(f'{H}/{m}/status.json','w'),indent=1,ensure_ascii=False)
print('ok')
