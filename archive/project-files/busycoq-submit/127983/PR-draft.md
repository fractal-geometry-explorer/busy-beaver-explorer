# Draft PR for ccz181078/busycoq (not opened)

NOT NEEDED (19 Nov 2026): a halting proof of this machine has already been submitted upstream by others, so this
draft will not be opened. It is kept for reference.

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-halt-1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LCHHH
(pushed to the fork on 19 Nov; one commit on BB6 33209bc, which is upstream's current BB6, adding
verify/M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LCHHH.v, 5,730 lines. The commit is authored as "Claude"; amend the
author before opening if you prefer.)

Before opening, check that no newer DeepMind PR covers this machine. If the PR for
1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- is open, link it: this file is that file with three things changed.

Title: Prove 1RB1RD\_1LC0RE\_1LD1LC\_1RA0LB\_0RD0RF\_0LC--- halts

```text
This adds a halting proof for the BB(6) holdout
1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC--- (bbchallenge id 127983), in one
file, verify/M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LCHHH.v. It is an
adaptation of the proof of #93 (M598, Alex Havrilla), and almost all of the
file is that proof.

Relation to #93. Mirrored and with states renamed (A->C, B->D, C->A, D->B),
this machine is 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA--- started in state
C. That table differs from the source table of M598
(1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---) only in F0: 0RA instead of
0LB. The engine is the one of the proof of
1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- (the same table started in B,
separate PR): M598 with the four base rules that pass through F0 restated
(rule_collision, rule_collide, rule_finishP, rule_defect0; they end in
CfgL l (11 X) = l <{B} 1 11 X instead of CfgJ l X = l <{C} 100 X) and every
lemma and engine case built on them redone. Against that file, only tm,
permState and the start (RAW C R, initFastC, C;; tape0) change.

run_ok : is_none (run_pow 19 initFastC) = true. The engine reaches a
halting configuration (F on a 1) after 427,055 fast steps, when the tape
holds about 2^4360 cells.

Checking. Coq 8.18.0 on a clean BB6 checkout (33209bc):
14,145 s with the VM (about 4 hours, with another long job on the same
machine), almost all of it run_ok. The file ends with Print Assumptions
halt, which prints: Closed under the global context.

Disclosure: the adaptation was done with the help of an AI assistant
(Claude), starting from #93, and checked by compiling it as described above.
```
