Title: 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- never halts

Base: BB6

This adds verify/H112769_*.v, which proves that the BB(6) holdout

    tm = 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---   (bbchallenge 112769)

never halts from the blank tape:

    Theorem H112769_OneRun.nonhalt : ~ halts tm c0.

Print Assumptions nonhalt: closed under the global context.

The machine. Write W = 110 and V = 100. At the start of every sweep the tape is

    0^inf C> 0 1 0  W^p  1111  W^x 11100 V^y  W^z 11100 V^w  ...  11 0^inf

(cfg p (lv x y (lv z w ...)) in the files): a counter W^p and a row of levels
lv u v = W^u 11100 V^v. One sweep takes the front level (x, y + 3) to
(x + 4, y), so a phase on an empty front acts like the Collatz-like map
y -> 4y/3. What happens at the end of a phase depends on y mod 3. The levels
behind the front form a mixed-radix counter whose digits grow every time they
are reset, and the y = 1 mod 3 regime runs a second bouncer that turns the
counter into new levels.

Proof.
- H112769_Base: tm, the tape words (rep n w s), rotation and merge lemmas
  for repeated words, a tape normaliser (tnorm/teq), and small helpers for
  chaining -->* and -->+ steps. Concrete runs are checked with busycoq's
  multistep_c under vm_compute.
- H112769_Rules, CarryRules, FrontRules, TailRules1, OneRules1, OneRules2,
  and the rule part of TailEnd are generated. Each lemma is one symbolic
  run, start -->+ end, for all values of its parameters. It is proved by
  concrete step chunks, crossings of repeated words (cross_r / cross_l, by
  induction), and rotations. The step counts of the Lean version are dropped,
  since only progress is needed.
- H112769_Macro: sweep, phase (by induction), the phase ends, and the start
  of the y = 1 regime.
- H112769_Carry, H112769_TailEnd, H112769_Deep: a carry that runs through
  any number of levels and comes back as a signal (C, or a run of V's), with
  the closed set of tape ends behind the levels (32 cases, tl 0 .. tl 31).
- H112769_Front: the end of a phase on a front, with the carry into
  everything behind it.
- H112769_One: the second bouncer and the copy stage of the y = 1 regime.
- H112769_Start: from the blank tape, 58,429 steps reach
  cfg 2 (lv 0 72 (lv 12 26 ...)), checked by computation.
- H112769_OneRun: the closed set Fam of configurations (a clean phase start,
  the start of the y = 1 regime, or a copy stage, each with size conditions
  and the tape behind it in the closed set). famStep shows that from every
  configuration in Fam the run reaches another one in at least one step.
  nonhalt follows from multistep_nonhalt and progress_nonhalt.

Files (in build order): H112769_Base, Rules, Macro, CarryRules, Carry,
TailRules1, TailEnd, Deep, FrontRules, Front, OneRules1, OneRules2, One,
Start, OneRun (15 files, about 6,800 lines, of which about 4,800 are
generated rule lemmas).

Check: in verify/, after the core up to Individual62.v, the 15 files
compile one after another with coqc -Q . BusyCoq in about 2 minutes with
Coq 8.18.0, on the BB6 head 1acb814.
coqchk -Q . BusyCoq BusyCoq.H112769_OneRun accepts it. Like Eqv_R04.v,
the files are not added to the Makefile's ALLVFILES.

Attribution.
- This is a port of the Lean 4 proof never_halts in
  fractal-geometry-explorer/busy-beaver-explorer,
  holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/lean (OneRun.lean and
  the files it imports). The structure, the closed sets and the lemma names
  follow it. The generated rule files come from the same symbolic traces as
  the Lean rule files, with a Coq back end.
- The machine name and id are from the bbchallenge BB(6) holdout list
  (https://wiki.bbchallenge.org/w/images/5/5e/BB6_holdouts_608.txt).
- The semantics, multistep_c and the nonhalt lemmas are busycoq's own
  (TM.v, Compute.v).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_014Lng7qHNCfvz1pyGDysZyY
