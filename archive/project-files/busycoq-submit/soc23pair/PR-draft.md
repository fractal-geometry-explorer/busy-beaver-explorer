# Draft upstream PR: Eqv_SOC23Pair (written 9 Dec 2026)

Status: **posted upstream by the user on 9 Dec 2026 as https://github.com/ccz181078/busycoq/pull/141.**

Target: ccz181078/busycoq, base `BB6`.
Source: https://github.com/fractal-geometry-explorer/busycoq, branch `claude/project-thread-cxqlx8` (one commit on the fork's BB6).
One file: `verify/Eqv_SOC23Pair.v` (556 lines; a copy is next to this file, with `build.log` and `coqchk.log`).

Before opening: `grep -l "1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---\|1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---" verify/*.v` on upstream BB6
should list only Eqv_v2.v (TM402, TM1238), as on 33209bc. If a newer upstream PR already links the pair, don't open this one.

## Title

Eqv_SOC23Pair: 1RB1LA\_1LC1RD\_1LA0LC\_1RE0RB\_1RB0RF\_0RB--- halts iff 1RB1LA\_1LC1RD\_1LA0LC\_1RE0RB\_1RB0RF\_1RC--- halts

## Description

```text
This adds verify/Eqv_SOC23Pair.v, which proves that two BB(6) holdouts
halt together:

    tm_a = 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---   (bbchallenge 53104)
    tm_b = 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---   (bbchallenge 114206)

    Theorem SOC23Pair.eqv : halts tm_a c0 <-> halts tm_b c0.

Print Assumptions SOC23Pair.eqv: closed under the global context.
Neither machine is decided; this turns two open holdouts into one
question. Eqv_v2.v already ties each of them to a relabelled table
(TM402 for tm_a, TM1238 for tm_b), but nothing linked the two, so this
merges those two classes.

Behaviour. The tables differ only in F0. Both are shift-overflow
counters: left of the head a binary counter with digits 11 / 10 counts
down, right of it a counter with digits 100 / 000 counts up. When the
left counter overflows, the right counter is re-read one cell shifted
(digits 001 / 000 behind a pad of 0 or 1 cells) and counted down, and
its overflow appends digits to the left counter. The tables differ only
where F reads 0, which happens inside these overflows, and all ten tape
rules the proof uses hold for both tables with the same right-hand
sides.

Proof. The file has four parts.
1. SOC23Model: a closed counter model in the style of SOC25Model in
   Eqv_WordPairs.v, with right digits of three cells instead of five.
   A record Machine holds eight tape rules with free parameters (LInc,
   RInc, LOv and five overflow rules R1-R5 of the shifted counters).
   Config has four shapes (cfgL, cfgR, cfgS0, cfgS1), f is a
   computable model step and P an invariant. f_spec: under P, f either
   gives a configuration that the machine reaches in at least one step
   and that satisfies P, or stops, and it stops only at a corner
   cfgL len 0 (2^len). The odd part / 2-adic valuation helper
   split_lowbit follows SOC25_Iter.v of PR #40.
2. SOC23Holdouts: both tables instantiate Machine (each rule proved by
   symbolic execution, es), both reach cfgL 2 0 5 from blank tape
   (esx), and a halt needs a corner on the orbit of f from there
   (halts_needs_corner). f does not depend on the machine, so it is one
   orbit for both.
3. SOC23Corner: every corner halts, for every len >= 1 (corner_halts).
   From cfgL len 0 (2^len) the left counter overflows into a shifted
   right counter that is twice too large and is counted all the way
   down; it overflows again and gains a digit (rule E1); the right part
   is then a counter of len-1 digits ended by 0011, counted up twice
   (the carry in between turns 0011 into 1011); then a fixed sweep
   halts (rule Hend). E1 and Hend are two more tape rules with free
   parameters, proved for both tables by symbolic execution. So
   halts_iff_corner b: each machine halts iff the orbit from
   cfgL 2 0 5 reaches a corner.
4. SOC23Pair.eqv is the two instances of halts_iff_corner chained.

Check: in verify/, after ES_v2, BinaryCounter_v2, SimplTape and
Individual62 are built, coqc -Q . BusyCoq Eqv_SOC23Pair.v takes about
30 s with Coq 8.20.1 on BB6 33209bc. coqchk -Q . BusyCoq
BusyCoq.Eqv_SOC23Pair accepts it ("Modules were successfully
checked"). Changing tm_a's F0 to 0LB makes the file fail.

Credits and related work.
- The holdout list and machine ids come from bbchallenge.org
  (https://bbchallenge.org); the class name "shift-overflow counter"
  is the community tracker's (bbchallenge wiki).
- The model follows ccz181078's SOC25Model (Eqv_WordPairs.v) and uses
  ccz181078's libraries in this repository: BinaryCounter_v2.v
  (BinDec / BinInc / BinDec2 counters, split_bound_v2/v3), ES_v2.v and
  SimplTape.v (symbolic execution es/esx, tape normalisation).
  Eqv_v2.v (ccz181078) gives
  the existing links to TM402 and TM1238.
- split_lowbit is adapted from SOC25_Iter.v in busycoq PR #40
  (Andrew McKnight).
- Google DeepMind's cryptids repository has segmented reductions of
  both machines (google-deepmind/cryptids PRs 71 and 72, Lean,
  Accelerations/SegmentedReduction/M_1RB1LA_..._0RBHHH.lean and
  ..._1RCHHH.lean). They prove that each machine's valid states are
  closed under its rules, not that the two machines halt together;
  their two files are the same text apart from the F0 transition.
  An independent Lean proof
  of the equivalence on DeepMind's library is in
  fractal-geometry-explorer/busy-beaver-explorer
  (tools/deepmind/segmented/pair-1RB1LA/, halts_iff_pair).
- The proof was written with the help of Claude (Anthropic), in
  fractal-geometry-explorer/busy-beaver-explorer
  (holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/coq/), where
  SOC23Match.v also narrows the corner condition to one equation at
  rule R5 (not part of this PR).
```
