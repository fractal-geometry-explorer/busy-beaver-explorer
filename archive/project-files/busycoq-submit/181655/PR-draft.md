# Draft PR for ccz181078/busycoq (not opened)

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-halt-1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LE
(pushed to the fork on 19 Nov; one commit on BB6 33209bc, which is upstream's current BB6, adding
verify/M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LE.v, 5,750 lines. The commit is authored as "Claude"; amend the
author before opening if you prefer.)

Before opening, check that no newer DeepMind PR covers this machine. On 18 Nov 2026, searching upstream PRs for the
machine name and its id found nothing. If the PR for 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- is open, link it.

Title: Prove 1RB1RA\_1LC0RD\_1LD1LB\_1LE0LF\_0RA---\_0LB0LE halts

```text
This adds a halting proof for the BB(6) holdout
1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE (bbchallenge id 181655), in one
file, verify/M_1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RAHHH_0LB0LE.v. It builds on
the proof of #93 (M598, Alex Havrilla), and almost all of the file is that
proof.

Reduction. With E and F exchanged, the table is
T4 = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA--- except at D0. T4 has 1RA
there, and this machine has a detour: 1LE, then 0RA and 1RA. If the cell
to the left is 0, the detour ends where 1RA ends. If it is 1, the machine
halts (E1). Lemma detour turns any halt of T4 into a halt of this machine,
for every configuration and number of steps.

T4 from state A. T4 differs from the source table of M598
(1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---) only in F0: 0RA instead of
0LB. Only the macro rules that pass through F0 change. In M598 they end in
CfgJ l X = l <{C} 100 X. Here they end in CfgL l (11 X) = l <{B} 1 11 X.
- The four base rules (rule_collision, rule_collide, rule_finishP,
  rule_defect0) are restated and proved.
- Every lemma and engine case built on them is redone: the collision and
  defect calls, the returns over PL words and DefWord a 0, the immediate
  defects of mode MR, the collisions of mode ML, and the fast right sweep
  (which also needs la >= 1). Their specs are updated to match.
- The start is RAW A R, and halts_iso is replaced by the detour lemma.
- run_ok : is_none (run_pow 19 initFastA) = true. The engine reaches a
  halting configuration of T4 (F on a 1) after 350,227 fast steps, when the
  tape holds about 2^3562 cells.
Everything else is M598 unchanged.

Checking. Coq 8.18.0 on BB6 33209bc: 110 minutes measured here with other
jobs running; an estimated 45 minutes on an idle machine. Almost all of it
is run_ok. The file ends with Print Assumptions halt, which prints: Closed
under the global context.

T4 is also the table of three other holdouts, started in B, C and D. Start
B (1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---) is proved halting by the
same engine in a separate PR. Starts C and D are still open.

Disclosure: the proof was written with the help of an AI assistant
(Claude), starting from #93, and checked by compiling it as described above.
```

## Commit message (on the branch)

```text
Prove 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE halts (PR 93's fast engine changed for T4, from start A, plus a detour lemma)

With E and F exchanged the machine is T4 = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA--- (PR 93's source table with
F0 changed from 0LB to 0RA) except D0, where a detour (1LE, then 0RA and 1RA) ends where T4's 1RA ends or halts
on a 1; lemma detour turns any halt of T4 into a halt of this machine. The rest is M598 with the four rules that
pass through F0 changed and every lemma built on them redone; the proved engine reaches a halt of T4 from start
A after 350,227 fast steps (run_pow 19). Print Assumptions halt: closed under the global context (Coq 8.18.0).
```
