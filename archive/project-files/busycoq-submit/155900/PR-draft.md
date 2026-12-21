# Draft PR for ccz181078/busycoq (not opened)

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/claude/project-thread-jipjbh
(two commits on BB6 33209bc, which is upstream's current BB6: the proof, then Print Assumptions at its end; adding verify/M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LDHHH.v,
5,728 lines. The commit is authored as "Claude"; amend the author before opening if you prefer.)

Before opening, check that no newer DeepMind PR covers this machine. On 18 Nov 2026, searching upstream PRs for the
machine name and its id found nothing.

Title: Prove 1RB0LC\_1RC1RA\_1LD0RE\_1LA1LD\_0RA0RF\_0LD--- halts

```text
This adds a halting proof for the BB(6) holdout
1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- (bbchallenge id 155900), in one
file, verify/M_1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LDHHH.v. It is an
adaptation of the proof of #93 (M598, Alex Havrilla), and almost all of the
file is that proof.
Against verify/M_1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RDHHH.v of #93 the
diff is 124 added or changed lines (diff the two files to review just
that).

Relation to #93. Mirrored and with states renamed (A->D, B->A, C->B, D->C),
this machine is 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA--- started in state
B. That table differs from the source table of M598
(1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---) only in F0: 0RA instead of
0LB. Only the macro rules that pass through F0 change. In M598 they end in
CfgJ l X = l <{C} 100 X. Here they end in CfgL l (11 X) = l <{B} 1 11 X.
Since 11 (D_word n) = D_word (1+n), this moves the +1 carry from the digit
on the left to the digit on the right.

Changes to M598.
- The four base rules are restated and proved:
    rule_collision : CfgL (l <* 001101) r -->* CfgL l (111111 *> r)
    rule_collide   : CfgR l (10 D0 D0 r) -->* CfgL l (D3 10 r)
    rule_finishP   : ... -->* CfgL l (D_word (2+b) *> r)
    rule_defect0   : ... -->* CfgL l (111111 *> D_word m *> 1 *> r)
- Every lemma and engine case built on them is redone. That covers:
  - the collision and defect calls (call_collision0, calls_collision,
    call_defect0, rule_collisionD, rule_defect0D);
  - the returns over PL words and DefWord a 0 (returnP_L, returnP_J,
    returnsP_*, def_k0_ML);
  - the immediate defects of mode MR and the collisions of mode ML;
  - the fast right sweep trySweepMR_a0. Over DefWord la lk it now leaves
    S (m+3) DefWord la (lk-3) and needs la >= 1 (through def_restart).
  The corresponding specs (doCallsD_spec, stepMR_imm_spec, def_rem_ML_spec,
  handleDefInSweep_spec, sweepLeft*_spec, stepML_col_spec,
  trySweepMR_a0_spec) are updated to match.
- tm, src_tm, permState, halts_iso and the start (RAW B R) are retargeted.
- run_ok : is_none (run_pow 19 initFastB) = true. The engine reaches a
  halting configuration (F on a 1) after 261,156 fast steps, when the tape
  holds about 2^2410 cells.

Everything else (the macro words, the run-length tapes, the rest of the
engine and its soundness proof) is M598 unchanged.

Checking. Coq 8.18.0 on a clean BB6 checkout (33209bc): about 33 minutes
with the VM, almost all of it run_ok. The file ends with Print Assumptions
halt, which prints: Closed under the global context.

The same table started in its other two states gives the holdouts
1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC--- and
1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---. The engine has run each of them
past 250,000 fast steps with no halt and no gap, so this file does not
settle them. The same engine started in state A also proves
1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE halting, in a separate PR.

Disclosure: the adaptation was done with the help of an AI assistant
(Claude), starting from #93, and checked by compiling it as described above.
```

## Commit message (on the branch)

```text
Prove 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- halts (PR 93's fast engine, changed for one transition)

The machine is the table of PR 93 (M598) with F0 changed from 0LB to 0RA, mirrored and renamed, started
in state B. The four base rules that pass through F0 end in <B 1 with 11 more on the right instead of
<C 100; they are restated and every lemma and engine case built on them is redone. The proved engine
reaches a halting configuration after 261,156 fast steps (run_pow 19). Coq 8.18.0, about 33 minutes
with the VM; Print Assumptions halt: closed under the global context.
```
